/*
 * Copyright 2026 Dakkshesh <beakthoven@gmail.com>
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

package io.github.beakthoven.TrickyStoreOSS.interceptors

import android.hardware.security.keymint.Algorithm
import android.hardware.security.keymint.KeyParameter
import android.hardware.security.keymint.KeyParameterValue
import android.hardware.security.keymint.KeyPurpose
import android.hardware.security.keymint.SecurityLevel
import android.hardware.security.keymint.Tag
import android.os.IBinder
import android.os.Parcel
import android.os.ServiceSpecificException
import android.security.keymaster.KeymasterDefs
import android.system.keystore2.Authorization
import android.system.keystore2.Domain
import android.system.keystore2.CreateOperationResponse
import android.system.keystore2.IKeystoreSecurityLevel
import android.system.keystore2.KeyDescriptor
import android.system.keystore2.KeyEntryResponse
import android.system.keystore2.KeyMetadata
import android.system.keystore2.KeyParameters
import android.system.keystore2.KeyPermission
import android.system.keystore2.ResponseCode
import androidx.annotation.Keep
import io.github.beakthoven.TrickyStoreOSS.AndroidUtils
import io.github.beakthoven.TrickyStoreOSS.CertificateGen
import io.github.beakthoven.TrickyStoreOSS.CertificateHack
import io.github.beakthoven.TrickyStoreOSS.CertificateUtils
import io.github.beakthoven.TrickyStoreOSS.PersistenceManager
import io.github.beakthoven.TrickyStoreOSS.config.PkgConfig
import io.github.beakthoven.TrickyStoreOSS.interceptors.InterceptorUtils.errorReply
import io.github.beakthoven.TrickyStoreOSS.interceptors.InterceptorUtils.getTransactCode
import io.github.beakthoven.TrickyStoreOSS.interceptors.InterceptorUtils.hasException
import io.github.beakthoven.TrickyStoreOSS.interceptors.InterceptorUtils.typedReply
import io.github.beakthoven.TrickyStoreOSS.logging.Logger
import io.github.beakthoven.TrickyStoreOSS.putCertificateChain
import java.security.KeyPair
import java.security.SecureRandom
import java.security.cert.Certificate
import java.io.File
import java.util.concurrent.ConcurrentHashMap

private const val MAX_ATTESTATION_CHALLENGE_BYTES = 128

class SecurityLevelInterceptor(private val original: IKeystoreSecurityLevel, private val level: Int) :
    BinderInterceptor() {
    override val interceptedCodes: IntArray by lazy {
        intArrayOf(generateKeyTransaction, createOperationTransaction, importKeyTransaction)
            .filter { it >= 0 }
            .toIntArray()
    }

    companion object {
        private const val EARLY_BOOT_ENDED = -73
        private const val MAX_PLAUSIBLE_TIMESTAMP_MS = 4_102_444_800_000L
        private val generateKeyTransaction = getTransactCode(IKeystoreSecurityLevel.Stub::class.java, "generateKey")
        private val createOperationTransaction =
            getTransactCode(IKeystoreSecurityLevel.Stub::class.java, "createOperation")
        private val importKeyTransaction = getTransactCode(IKeystoreSecurityLevel.Stub::class.java, "importKey")

        private val secureRandom = SecureRandom()

        private val softwareImportTags = setOf(
            Tag.ALGORITHM, Tag.KEY_SIZE, Tag.EC_CURVE, Tag.RSA_PUBLIC_EXPONENT,
            Tag.PURPOSE, Tag.DIGEST, Tag.PADDING, Tag.NO_AUTH_REQUIRED,
            Tag.ATTESTATION_CHALLENGE, Tag.CERTIFICATE_SUBJECT, Tag.CERTIFICATE_SERIAL,
            Tag.CERTIFICATE_NOT_BEFORE, Tag.CERTIFICATE_NOT_AFTER,
            Tag.APPLICATION_ID, Tag.APPLICATION_DATA,
            Tag.RSA_OAEP_MGF_DIGEST,
        )

        private fun softwareAsymmetricPurposesSupported(params: CertificateGen.KeyGenParameters): Boolean {
            val allowed = when (params.algorithm) {
                Algorithm.EC -> setOf(KeyPurpose.SIGN, KeyPurpose.VERIFY, KeyPurpose.AGREE_KEY, KeyPurpose.ATTEST_KEY)
                Algorithm.RSA -> setOf(KeyPurpose.SIGN, KeyPurpose.VERIFY, KeyPurpose.ENCRYPT, KeyPurpose.DECRYPT, KeyPurpose.ATTEST_KEY)
                else -> return false
            }
            // Wrapped-key import is still served by the real HAL; its wrapping
            // parent must stay there as well.
            return params.purpose.isNotEmpty() && params.purpose.all { it in allowed }
        }

        private fun softwareStrongBoxSupported(level: Int, params: CertificateGen.KeyGenParameters): Boolean {
            if (level != SecurityLevel.STRONGBOX) return true
            // Hardware StrongBox KeyMint accepts EC P-256 and RSA-2048; forward atypical
            // sizes/curves (such as RSA-4096 or EC P-384/P-521) to the real HAL.
            return when (params.algorithm) {
                Algorithm.EC ->
                    CertificateGen.effectiveKeySize(params) == 256 &&
                        (params.ecCurveName == null || params.ecCurve == 1)
                Algorithm.RSA -> params.keySize == 2048
                else -> false
            }
        }

        private fun softwarePolicySupported(params: Array<KeyParameter>): Boolean {
            val noAuth = params.filter { it.tag == Tag.NO_AUTH_REQUIRED }
            if (noAuth.size != 1 || runCatching { !noAuth.single().value.boolValue }.getOrDefault(true)) return false
            return params.none {
                it.tag == Tag.USER_SECURE_ID ||
                    it.tag == Tag.USER_AUTH_TYPE ||
                    it.tag == Tag.AUTH_TIMEOUT ||
                    it.tag == Tag.ALLOW_WHILE_ON_BODY ||
                    it.tag == Tag.TRUSTED_USER_PRESENCE_REQUIRED ||
                    it.tag == Tag.TRUSTED_CONFIRMATION_REQUIRED ||
                    it.tag == Tag.UNLOCKED_DEVICE_REQUIRED ||
                    it.tag == Tag.EARLY_BOOT_ONLY ||
                    it.tag == Tag.ROLLBACK_RESISTANCE ||
                    it.tag == Tag.STORAGE_KEY ||
                    it.tag == Tag.IDENTITY_CREDENTIAL_KEY ||
                    it.tag == Tag.MIN_SECONDS_BETWEEN_OPS ||
                    it.tag == Tag.MAX_USES_PER_BOOT
            }
        }

        @Keep val keys = ConcurrentHashMap<Key, Info>()

        @Keep val keyPairs = ConcurrentHashMap<Key, Pair<KeyPair, List<Certificate>>>()

        @Keep val skipLeafHacks = ConcurrentHashMap<Key, Boolean>()

        @Keep val keysByNspace = ConcurrentHashMap<Long, Key>()

        @Keep val patchedResponses = ConcurrentHashMap<Key, KeyEntryResponse>()

        @Keep fun getKeyPairs(uid: Int, alias: String): Pair<KeyPair, List<Certificate>>? = keyPairs[Key(uid, alias)]

        @Keep
        fun findAliasForNspace(uid: Int, nspace: Long): String? {
            val key = keysByNspace[nspace]?.takeIf { it.uid == uid } ?: return null
            return key.alias
        }

        enum class AccessAction(val permission: Int) {
            GET_INFO(KeyPermission.GET_INFO),
            USE(KeyPermission.USE),
            UPDATE(KeyPermission.UPDATE),
            DELETE(KeyPermission.DELETE),
            GRANT(KeyPermission.GRANT),
        }

        enum class DescriptorProvenance { APP_OWNER, KEY_ID_OWNER, GRANT }

        data class AuthorizedKey(
            val key: Key,
            val info: Info?,
            val provenance: DescriptorProvenance,
            val accessVector: Int,
            val allowed: Boolean,
        )

        @Keep val grants = ConcurrentHashMap<Long, GrantInfo>()

        private fun grantedAccessVector(key: Key, granteeUid: Int): Int? {
            var found = false
            var mask = 0
            for (g in grants.values) {
                if (g.key == key && g.granteeUid == granteeUid) {
                    found = true
                    mask = mask or g.accessVector
                }
            }
            return if (found) mask else null
        }

        @Keep
        fun resolveAuthorizedKey(uid: Int, descriptor: KeyDescriptor, action: AccessAction): AuthorizedKey? {
            val key: Key
            val provenance: DescriptorProvenance
            val accessVector: Int
            when (descriptor.domain) {
                Domain.APP -> {
                    // Domain.APP ignores the supplied namespace. Its access tuple
                    // is always (APP, calling UID, alias), including raw AIDL callers
                    // whose default-constructed descriptor has nspace == 0.
                    key = descriptor.alias?.let { Key(uid, it) } ?: return null
                    provenance = DescriptorProvenance.APP_OWNER
                    accessVector = OWNER_ACCESS
                }
                Domain.KEY_ID -> {
                    val target = keysByNspace[descriptor.nspace] ?: return null
                    key = target
                    if (target.uid == uid) {
                        provenance = DescriptorProvenance.KEY_ID_OWNER
                        accessVector = OWNER_ACCESS
                    } else {
                        // Granted keys keep their owner UID in keysByNspace; resolve cross-UID
                        // KEY_ID lookups via active grants for that key and calling UID.
                        val grantedAccess = grantedAccessVector(target, uid) ?: return null
                        provenance = DescriptorProvenance.GRANT
                        accessVector = grantedAccess
                    }
                }
                Domain.GRANT -> {
                    val grant = grants[descriptor.nspace]?.takeIf { it.granteeUid == uid } ?: return null
                    key = grant.key
                    provenance = DescriptorProvenance.GRANT
                    accessVector = grant.accessVector
                }
                else -> return null
            }
            return withKeyLock(key) {
                if (descriptor.domain == Domain.KEY_ID && keysByNspace[descriptor.nspace] != key) return@withKeyLock null
                if (descriptor.domain == Domain.GRANT && grants[descriptor.nspace]?.let {
                        it.granteeUid == uid && it.key == key
                    } != true) return@withKeyLock null
                val effectiveAccess =
                    if (descriptor.domain == Domain.KEY_ID && key.uid != uid) {
                        grantedAccessVector(key, uid) ?: return@withKeyLock null
                    } else {
                        accessVector
                    }
                AuthorizedKey(
                    key,
                    keys[key],
                    provenance,
                    effectiveAccess,
                    effectiveAccess and action.permission != 0,
                )
            }
        }

        private const val OWNER_ACCESS = KeyPermission.GET_INFO or KeyPermission.USE or KeyPermission.UPDATE or
            KeyPermission.DELETE or KeyPermission.GRANT

        /**
         * Validate the access vector of a keystore2 grant request.
         *
         * A grant is a delegation of permissions the caller already has; it is
         * not a way to mint permissions.  In particular, AOSP never allows the
         * GRANT bit to be granted again, and a regular app cannot manufacture
         * privileged bits such as MANAGE_BLOB.  Keep this check next to the
         * descriptor resolver so forged and forwarded-key paths use the same
         * policy.
         */
        @Keep
        fun isGrantRequestAllowed(uid: Int, descriptor: KeyDescriptor, requestedAccess: Int): Boolean {
            if (requestedAccess and KeyPermission.GRANT != 0) return false
            val resolved = resolveAuthorizedKey(uid, descriptor, AccessAction.GRANT) ?: return false
            if (!resolved.allowed) return false
            return (requestedAccess and resolved.accessVector) == requestedAccess
        }

        @Keep
        fun resolveDesignatedAttestationKey(uid: Int, descriptor: KeyDescriptor): AuthorizedKey? =
            resolveAuthorizedKey(uid, descriptor, AccessAction.USE)?.takeIf { it.allowed }

        @Keep
        fun findGeneratedKey(uid: Int, descriptor: KeyDescriptor): Info? =
            resolveAuthorizedKey(uid, descriptor, AccessAction.GET_INFO)?.takeIf { it.allowed }?.info

        @Keep
        fun resolvePatchedResponse(uid: Int, descriptor: KeyDescriptor): KeyEntryResponse? {
            val resolved = resolveAuthorizedKey(uid, descriptor, AccessAction.GET_INFO)?.takeIf { it.allowed } ?: return null
            return patchedResponses[resolved.key]
        }

        @Keep fun isPatchedKey(key: Key): Boolean = keys.containsKey(key) || patchedResponses.containsKey(key)

        @Keep
        fun shouldSkipLeafHackFor(uid: Int, descriptor: KeyDescriptor): Boolean {
            val resolved = resolveAuthorizedKey(uid, descriptor, AccessAction.GET_INFO)?.takeIf { it.allowed }
                ?: return false
            return skipLeafHacks[resolved.key] ?: false
        }

        @Keep
        fun resolveKey(uid: Int, descriptor: KeyDescriptor): Key? =
            resolveAuthorizedKey(uid, descriptor, AccessAction.GET_INFO)?.takeIf { it.allowed }?.key

        @Keep
        fun updateKeyCertChain(key: Key, publicCert: ByteArray?, certificateChain: ByteArray?): Boolean = withKeyLock(key) {
            val info = keys[key] ?: return@withKeyLock false
            val certs = runCatching {
                with(CertificateUtils) {
                    (publicCert?.toCertificate()?.let { listOf<Certificate>(it) } ?: emptyList()) +
                        (certificateChain?.toCertificates() ?: emptyList())
                }
            }.getOrNull() ?: return@withKeyLock false
            val metadata = copyMetadata(info.response.metadata) ?: return@withKeyLock false
            val ownerIdentity = PkgConfig.getPm()?.let { AndroidUtils.packageSigningIdentityFingerprint(it, key.uid) }
                ?: return@withKeyLock false
            metadata.certificate = publicCert
            metadata.certificateChain = certificateChain
            metadata.modificationTimeMs = System.currentTimeMillis()
            val saved = PersistenceManager.saveKey(
                key.uid, key.alias, metadata.keySecurityLevel, false, metadata.key?.nspace ?: 0L,
                Domain.APP, info.keyPair, info.secretKey, certs, marshalMetadata(metadata), info.params,
                currentUseState(key, info.params), ownerIdentity,
            )
            if (!saved) {
                Logger.e("Unable to persist certificate update uid=${key.uid} alias=${key.alias}")
                return@withKeyLock false
            }
            info.response.metadata = metadata
            patchedResponses[key]?.metadata = copyMetadata(metadata) ?: metadata
            info.keyPair?.let { keyPairs[key] = it to certs }
            skipLeafHacks.remove(key)
            true
        }

        private fun copyMetadata(metadata: KeyMetadata): KeyMetadata? =
            marshalMetadata(metadata)?.let(::unmarshalMetadata)

        private fun unmarshalMetadata(bytes: ByteArray): KeyMetadata? = runCatching {
            Parcel.obtain().let { p ->
                try {
                    p.unmarshall(bytes, 0, bytes.size)
                    p.setDataPosition(0)
                    p.readTypedObject(KeyMetadata.CREATOR)
                } finally {
                    p.recycle()
                }
            }
        }.getOrNull()

        private fun marshalMetadata(metadata: KeyMetadata): ByteArray? = runCatching {
            Parcel.obtain().let { p ->
                try {
                    p.writeTypedObject(metadata, 0)
                    p.marshall()
                } finally {
                    p.recycle()
                }
            }
        }.getOrNull()

        private fun currentUseState(key: Key, params: CertificateGen.KeyGenParameters): PersistenceManager.UseState? =
            if (params.usageCountLimit <= 0 && params.maxUsesPerBoot <= 0) null else
                PersistenceManager.UseState(
                    usageRemaining[key], perBootRemaining[key], bootIdentity(),
                )

        @Keep val usageRemaining = ConcurrentHashMap<Key, Int>()
        @Keep val perBootRemaining = ConcurrentHashMap<Key, Int>()
        private val usageLocks = ConcurrentHashMap<Key, Any>()

        internal fun <T> withKeyLock(key: Key, action: () -> T): T =
            synchronized(usageLocks.computeIfAbsent(key) { Any() }, action)

        private fun syncTrackedUsage(
            params: CertificateGen.KeyGenParameters,
            lifetime: Int?,
            perBoot: Int?,
        ) {
            params.usageTracker.lifetimeRemaining = if (params.usageCountLimit > 0) lifetime else null
            params.usageTracker.perBootRemaining = if (params.maxUsesPerBoot > 0) perBoot else null
            params.usageTracker.initialized = true
        }

        private fun remainingFor(
            key: Key,
            params: CertificateGen.KeyGenParameters,
        ): Pair<Int?, Int?> {
            val tracker = params.usageTracker
            if (keys[key]?.params === params) {
                val lifetime =
                    if (params.usageCountLimit > 0) {
                        usageRemaining[key]
                            ?: if (tracker.initialized) tracker.lifetimeRemaining else params.usageCountLimit
                    } else {
                        null
                    }
                val perBoot =
                    if (params.maxUsesPerBoot > 0) {
                        perBootRemaining[key]
                            ?: if (tracker.initialized) tracker.perBootRemaining else params.maxUsesPerBoot
                    } else {
                        null
                    }
                return lifetime to perBoot
            }
            // Key instance is no longer active (retired on exhaustion or replaced under the same alias).
            val lifetime =
                if (params.usageCountLimit > 0) {
                    if (tracker.initialized) tracker.lifetimeRemaining ?: 0 else 0
                } else {
                    null
                }
            val perBoot =
                if (params.maxUsesPerBoot > 0) {
                    if (tracker.initialized) tracker.perBootRemaining ?: 0 else 0
                } else {
                    null
                }
            return lifetime to perBoot
        }

        private fun ensureUsageAvailableLocked(
            key: Key,
            params: CertificateGen.KeyGenParameters,
        ): Pair<Int?, Int?> {
            val remaining = remainingFor(key, params)
            val (lifetimeBefore, perBootBefore) = remaining
            if ((params.usageCountLimit > 0 && (lifetimeBefore ?: 0) <= 0) ||
                (params.maxUsesPerBoot > 0 && (perBootBefore ?: 0) <= 0)
            ) {
                throw ServiceSpecificException(KeymasterDefs.KM_ERROR_KEY_MAX_OPS_EXCEEDED, "Key usage limit exhausted")
            }
            return remaining
        }

        private fun consumeUsageLocked(
            key: Key,
            params: CertificateGen.KeyGenParameters,
        ) {
            val (lifetimeBefore, perBootBefore) = ensureUsageAvailableLocked(key, params)
            // A running operation keeps its original key material across alias replacement.
            // Consume its own remaining budget without altering or retiring the replacement key.
            if (keys[key]?.params !== params) {
                syncTrackedUsage(params, lifetimeBefore?.minus(1), perBootBefore?.minus(1))
                return
            }
            val mapLifetimeBefore = usageRemaining[key]
            val mapPerBootBefore = perBootRemaining[key]
            if (params.usageCountLimit > 0) usageRemaining[key] = lifetimeBefore!! - 1
            if (params.maxUsesPerBoot > 0) perBootRemaining[key] = perBootBefore!! - 1
            val metadata = keys[key]?.response?.metadata
            val oldAuthorizations = metadata?.authorizations
            if (params.usageCountLimit > 0 && metadata != null) {
                metadata.authorizations = oldAuthorizations?.map { auth ->
                    if (auth.keyParameter.tag != Tag.USAGE_COUNT_LIMIT) auth else Authorization().apply {
                        securityLevel = auth.securityLevel
                        keyParameter = KeyParameter().apply {
                            tag = Tag.USAGE_COUNT_LIMIT
                            value = KeyParameterValue.integer(usageRemaining[key]!!)
                        }
                    }
                }?.toTypedArray()
            }
            if (!persistUsageState(key)) {
                if (metadata != null) metadata.authorizations = oldAuthorizations
                if (mapLifetimeBefore == null) usageRemaining.remove(key) else usageRemaining[key] = mapLifetimeBefore
                if (mapPerBootBefore == null) perBootRemaining.remove(key) else perBootRemaining[key] = mapPerBootBefore
                throw ServiceSpecificException(ResponseCode.SYSTEM_ERROR, "Unable to persist key usage")
            }
            syncTrackedUsage(params, usageRemaining[key], perBootRemaining[key])
            if (params.usageCountLimit > 0 && usageRemaining[key] == 0 && !cleanupKey(key.uid, key.alias))
                throw ServiceSpecificException(ResponseCode.SYSTEM_ERROR, "Unable to retire exhausted key")
        }

        @Keep
        fun <T> finishWithUsage(
            key: Key?,
            params: CertificateGen.KeyGenParameters,
            action: () -> T,
        ): T {
            if (key == null || (params.usageCountLimit <= 0 && params.maxUsesPerBoot <= 0)) {
                return action()
            }
            return withKeyLock(key) {
                ensureUsageAvailableLocked(key, params)
                val result = action()
                consumeUsageLocked(key, params)
                result
            }
        }

        @Keep
        fun consumeUsage(key: Key, params: CertificateGen.KeyGenParameters) {
            if (params.usageCountLimit <= 0 && params.maxUsesPerBoot <= 0) return
            withKeyLock(key) {
                consumeUsageLocked(key, params)
            }
        }

        private fun persistUsageState(key: Key): Boolean {
            val info = keys[key] ?: return false
            val metadata = marshalMetadata(info.response.metadata) ?: return false
            return PersistenceManager.saveKey(
                key.uid, key.alias, info.response.metadata.keySecurityLevel, skipLeafHacks[key] == true,
                info.response.metadata.key?.nspace ?: 0L, Domain.KEY_ID, info.keyPair, info.secretKey,
                keyPairs[key]?.second, metadata, info.params, currentUseState(key, info.params),
                PkgConfig.getPm()?.let { AndroidUtils.packageSigningIdentityFingerprint(it, key.uid) },
            )
        }

        private fun bootIdentity(): String? = runCatching {
            File("/proc/sys/kernel/random/boot_id").readText().trim().takeIf { it.isNotEmpty() }
        }.getOrNull()

        private fun normalizeModificationTime(value: Long): Long {
            val now = System.currentTimeMillis()
            return if (value in 1..4_102_444_800L && value <= now / 1000L) value * 1000L else value
        }

        @Keep
        fun cleanupKey(uid: Int, alias: String): Boolean {
            val k = Key(uid, alias)
            return withKeyLock(k) {
                if (!PersistenceManager.deleteKey(uid, alias)) return@withKeyLock false
                keys[k]?.params?.let { oldParams ->
                    if (!oldParams.usageTracker.initialized) {
                        syncTrackedUsage(oldParams, usageRemaining[k], perBootRemaining[k])
                    }
                }
                (keys[k]?.response?.metadata?.key?.nspace
                    ?: patchedResponses[k]?.metadata?.key?.nspace)?.let { keysByNspace.remove(it, k) }
                keys.remove(k)
                keyPairs.remove(k)
                skipLeafHacks.remove(k)
                patchedResponses.remove(k)
                usageRemaining.remove(k)
                perBootRemaining.remove(k)
                grants.values.removeIf { it.key == k }
                CertificateHack.leafAlgorithms.remove(CertificateHack.KeyIdentifier(alias, uid))
                true
            }
        }

        @Keep
        fun invalidatePatchedResponses() {
            patchedResponses.clear()
            CertificateHack.clearLeafAlgorithms()
        }
    }

    data class Key(val uid: Int, val alias: String)

    data class Info(
        val keyPair: KeyPair?,
        val secretKey: javax.crypto.SecretKey?,
        val response: KeyEntryResponse,
        val params: CertificateGen.KeyGenParameters,
    )

    data class GrantInfo(val ownerUid: Int, val granteeUid: Int, val key: Key, val accessVector: Int = 0)

    override fun onPreTransact(
        target: IBinder,
        code: Int,
        flags: Int,
        callingUid: Int,
        callingPid: Int,
        data: Parcel,
    ): Result {
        if (code == importKeyTransaction) {
            if (!PkgConfig.needHack(callingUid) && !PkgConfig.needGenerate(callingUid)) return Skip
            val result = runCatching {
                data.enforceInterface(IKeystoreSecurityLevel.DESCRIPTOR)
                val descriptor = data.readTypedObject(KeyDescriptor.CREATOR) ?: return@runCatching null
                val parent = data.readTypedObject(KeyDescriptor.CREATOR)
                val params = data.createTypedArray(KeyParameter.CREATOR) ?: return@runCatching null
                val importFlags = data.readInt()
                val keyData = data.createByteArray() ?: return@runCatching null
                val ordinaryApp = callingUid % 100000 in 10000..19999 && descriptor.domain == Domain.APP &&
                    descriptor.alias != null
                val algorithm = params.firstOrNull { it.tag == Tag.ALGORITHM }
                    ?.let { runCatching { it.value.algorithm }.getOrNull() }
                if (ordinaryApp && parent == null && algorithm in setOf(Algorithm.EC, Algorithm.RSA) &&
                    params.any { it.tag == Tag.EARLY_BOOT_ONLY }) {
                    // Match TEE80's explicit import guard. Ordinary target apps
                    // run after earlyBootEnded; do not depend on vendor import validation.
                    return errorReply(EARLY_BOOT_ENDED, "Early boot has ended")
                }
                if (!PkgConfig.needGenerate(callingUid)) return@runCatching null
                // Keep system/RKP, privileged domains, authorization-bound keys and unsupported
                // imports in hardware. Only supported ordinary APP material uses this path.
                if (callingUid % 100000 !in 10000..19999 || descriptor.domain != Domain.APP || descriptor.alias == null ||
                    parent != null || importFlags != 0 || !softwarePolicySupported(params) ||
                    params.any { it.tag !in softwareImportTags } ||
                    params.count { it.tag == Tag.APPLICATION_ID } > 1 ||
                    params.count { it.tag == Tag.APPLICATION_DATA } > 1) return@runCatching null
                val kgp = CertificateGen.KeyGenParameters(params)
                if (!kgp.noAuthRequiredIsValid ||
                    (kgp.attestationChallenge?.size ?: 0) > MAX_ATTESTATION_CHALLENGE_BYTES)
                    return@runCatching null
                validateGenerationPurposes(kgp)?.let {
                    return errorReply(it, "ATTEST_KEY must be exclusive")
                }
                if (!softwareAsymmetricPurposesSupported(kgp)) return@runCatching null
                val mayInferKeySizeFromPkcs8 =
                    (kgp.algorithm == Algorithm.RSA && kgp.keySize == 0) ||
                        (kgp.algorithm == Algorithm.EC && kgp.keySize == 0 && kgp.ecCurveName == null)
                if (!mayInferKeySizeFromPkcs8 && !softwareStrongBoxSupported(level, kgp)) {
                    return@runCatching null
                }
                val pair = CertificateGen.importAsymmetricKey(callingUid, descriptor, kgp, keyData, level)
                    ?: return@runCatching null
                if (!softwareStrongBoxSupported(level, kgp)) return@runCatching null
                storeGeneratedKey(callingUid, descriptor, kgp, pair.first, null, pair.second,
                    PkgConfig.needHack(callingUid), imported = true)
            }.onFailure { Logger.e("Unable to handle imported attestation parent; forwarding", it) }.getOrNull()
            return result ?: Continue
        }
        if (code == generateKeyTransaction) {
            Logger.d("intercept key gen uid=$callingUid pid=$callingPid")
            val raw = runCatching {
                data.enforceInterface(IKeystoreSecurityLevel.DESCRIPTOR)
                val keyDescriptor = data.readTypedObject(KeyDescriptor.CREATOR) ?: return@runCatching
                val attestationKeyDescriptor = data.readTypedObject(KeyDescriptor.CREATOR)
                val params = data.createTypedArray(KeyParameter.CREATOR)!!
                val aFlags = data.readInt()
                val entropy = data.createByteArray()
                val hasSoftwareTarget = PkgConfig.needGenerate(callingUid)
                val hasLeafTarget = PkgConfig.needHack(callingUid)
                if (!hasSoftwareTarget && !hasLeafTarget) return Skip
                if (!softwarePolicySupported(params)) {
                    Logger.i("Forwarding unsupported or incomplete authorization policy uid=$callingUid")
                    return Continue
                }
                val kgp = CertificateGen.KeyGenParameters(params)
                if (!kgp.noAuthRequiredIsValid) return Continue
                if (hasSoftwareTarget) validateGenerationPurposes(kgp)?.let {
                    return errorReply(it, "ATTEST_KEY must be exclusive")
                }
                if (params.count { it.tag == Tag.APPLICATION_ID } > 1 ||
                    params.count { it.tag == Tag.APPLICATION_DATA } > 1)
                    return errorReply(KeymasterDefs.KM_ERROR_INVALID_ARGUMENT, "Duplicate application binding")
                val challenge = kgp.attestationChallenge
                if (challenge != null && challenge.size > MAX_ATTESTATION_CHALLENGE_BYTES) {
                    Logger.i(
                        "Rejecting oversized attestation challenge (${challenge.size}B > $MAX_ATTESTATION_CHALLENGE_BYTES) uid=$callingUid alias=${keyDescriptor.alias}"
                    )
                    return errorReply(KeymasterDefs.KM_ERROR_INVALID_INPUT_LENGTH, "Oversized attestation challenge")
                }
                if (keyDescriptor.alias == null) {
                    Logger.d("KeyDescriptor has null alias (KEY_ID domain), passing through to real keystore")
                    return Skip
                }
                if (params.any { it.tag == Tag.CREATION_DATETIME }) {
                    Logger.i("Rejecting caller-supplied CREATION_DATETIME uid=$callingUid alias=${keyDescriptor.alias}")
                    return errorReply(ResponseCode.INVALID_ARGUMENT, "CREATION_DATETIME is auto-injected")
                }
                val hasDeviceIdAttestation = params.any {
                    it.tag == Tag.ATTESTATION_ID_IMEI ||
                        it.tag == Tag.ATTESTATION_ID_MEID ||
                        it.tag == Tag.ATTESTATION_ID_SERIAL ||
                        it.tag == Tag.ATTESTATION_ID_SECOND_IMEI ||
                        it.tag == Tag.DEVICE_UNIQUE_ATTESTATION
                }
                if (
                    hasDeviceIdAttestation &&
                        !PkgConfig.hasPermissionForUid(callingUid, "android.permission.READ_PRIVILEGED_PHONE_STATE")
                ) {
                    Logger.i("Rejecting device ID attestation without READ_PRIVILEGED_PHONE_STATE uid=$callingUid")
                    return errorReply(
                        KeymasterDefs.KM_ERROR_CANNOT_ATTEST_IDS,
                        "Caller lacks READ_PRIVILEGED_PHONE_STATE",
                    )
                }
                if (attestationKeyDescriptor != null) {
                    val designated = resolveAuthorizedKey(callingUid, attestationKeyDescriptor, AccessAction.USE)
                    if (designated?.info == null) {
                        return if (PkgConfig.needHack(callingUid)) Continue else Skip
                    }
                    if (!designated.allowed) return errorReply(ResponseCode.PERMISSION_DENIED, "USE permission not granted")
                    if (designated.info.params.purpose != listOf(KeyPurpose.ATTEST_KEY)) {
                        return errorReply(KeymasterDefs.KM_ERROR_INVALID_ARGUMENT, "Designated key is not an ATTEST_KEY")
                    }
                    if (hasSoftwareTarget && challenge == null) {
                        return errorReply(
                            KeymasterDefs.KM_ERROR_ATTESTATION_CHALLENGE_MISSING,
                            "Designated attestation key requires an attestation challenge",
                        )
                    }
                }
                val forceForge = hasSoftwareTarget
                when {
                    forceForge -> {
                        val isAsymmetric = kgp.algorithm == Algorithm.EC || kgp.algorithm == Algorithm.RSA
                        if (!isAsymmetric) {
                            // Symmetric keys are never used for attestation, so forging them
                            // gains nothing and breaks apps whose AES/HMAC operations don't
                            // match the forged key's parameters (e.g. AES-GCM decrypt without
                            // a digest tag -> KM_ERROR_UNSUPPORTED_DIGEST from authorizeOperation).
                            // Forward to the real keystore instead.
                            Logger.d(
                                "generateKey: forwarding symmetric key uid=$callingUid alias=${keyDescriptor.alias}"
                            )
                            return Continue
                        }
                        if (kgp.algorithm == Algorithm.EC) {
                            val curveBits = when (kgp.ecCurve) { 0 -> 224; 1 -> 256; 2 -> 384; 3 -> 521; else -> 0 }
                            if (params.count { it.tag == Tag.EC_CURVE } != 1 || curveBits == 0 ||
                                (kgp.keySize != 0 && kgp.keySize != curveBits)) {
                                // Curve25519 operations belong to the real HAL; malformed curve
                                // requests also need its validation rather than a synthetic key.
                                return Continue
                            }
                        }
                        if (!softwareAsymmetricPurposesSupported(kgp)) {
                            return Continue
                        }
                        if (!softwareStrongBoxSupported(level, kgp)) {
                            return Continue
                        }
                        val pair =
                            CertificateGen.generateKeyPair(
                                callingUid,
                                keyDescriptor,
                                attestationKeyDescriptor,
                                kgp,
                                level,
                            ) ?: return errorReply(KeymasterDefs.KM_ERROR_UNKNOWN_ERROR, "Software attestation generation failed")
                        return storeGeneratedKey(
                            callingUid,
                            keyDescriptor,
                            kgp,
                            pair.first,
                            null,
                            pair.second,
                            PkgConfig.needHack(callingUid),
                        )
                    }
                    PkgConfig.needHack(callingUid) -> {
                        skipLeafHacks.remove(Key(callingUid, keyDescriptor.alias))
                        Logger.d(
                            "generateKey: forwarding non-attestation key uid=$callingUid alias=${keyDescriptor.alias}"
                        )
                        return Continue
                    }
                    else -> return Skip
                }
            }
            raw.onFailure { Logger.e("parse key gen request", it) }
        }
        if (code == createOperationTransaction) {
            val raw = runCatching {
                data.enforceInterface(IKeystoreSecurityLevel.DESCRIPTOR)
                val descriptor = data.readTypedObject(KeyDescriptor.CREATOR) ?: return@runCatching null
                val resolved = resolveAuthorizedKey(callingUid, descriptor, AccessAction.USE)
                if (resolved == null || resolved.info == null) return@runCatching null
                if (!resolved.allowed) {
                    return@runCatching errorReply(ResponseCode.PERMISSION_DENIED, "USE permission not granted")
                }
                val info = resolved.info
                if (!info.params.noAuthRequiredIsValid) {
                    return@runCatching errorReply(ResponseCode.PERMISSION_DENIED, "Legacy or unsupported authorization policy")
                }
                val opParams = data.createTypedArray(KeyParameter.CREATOR) ?: emptyArray<KeyParameter>()
                // AIDL: createOperation(KeyDescriptor, KeyParameter[], boolean force)
                val force = data.dataAvail() > 0 && data.readBoolean()
                if (force) {
                    Logger.i("createOperation rejected: forced op uid=$callingUid alias=${descriptor.alias}")
                    return@runCatching errorReply(
                        ResponseCode.PERMISSION_DENIED,
                        "Forced operations require system privilege",
                    )
                }
                val key = resolveKey(callingUid, descriptor)
                if (key != null &&
                    ((info.params.usageCountLimit > 0 && (usageRemaining[key] ?: info.params.usageCountLimit) <= 0) ||
                        (info.params.maxUsesPerBoot > 0 && (perBootRemaining[key] ?: info.params.maxUsesPerBoot) <= 0))
                ) {
                    Logger.i("createOperation: usage exhausted uid=$callingUid alias=${descriptor.alias}")
                    return@runCatching errorReply(KeymasterDefs.KM_ERROR_KEY_MAX_OPS_EXCEEDED, "Key usage limit exhausted")
                }
                val opRequest = OpRequest.parse(opParams)
                val errCode = authorizeOperation(info.params, opRequest)
                if (errCode != null) {
                    Logger.i(
                        "createOperation rejected for uid=$callingUid alias=${descriptor.alias} nspace=${descriptor.nspace}: KM error $errCode"
                    )
                    return@runCatching errorReply(errCode, "Operation not authorized")
                }
                Logger.d(
                    "createOperation: serving software operation for uid=$callingUid alias=${descriptor.alias} nspace=${descriptor.nspace}"
                )
                val op = SoftwareOperationBinder.create(info, opRequest, resolveKey(callingUid, descriptor), callingUid, level)
                val response =
                    CreateOperationResponse().apply {
                        iOperation = op
                        parameters = op.beginParameters?.let { KeyParameters().apply { keyParameter = it } }
                    }
                typedReply(response)
            }
            val result =
                raw.fold(
                    onSuccess = { it },
                    onFailure = {
                        Logger.e("handle createOperation request", it)
                        errorReply(
                            (it as? android.os.ServiceSpecificException)?.errorCode ?: ResponseCode.SYSTEM_ERROR,
                            "Software operation failed",
                        )
                    },
                )
            if (result != null) return result
        }
        return Skip
    }

    override fun onPostTransact(
        target: IBinder,
        code: Int,
        flags: Int,
        callingUid: Int,
        callingPid: Int,
        data: Parcel,
        reply: Parcel?,
        resultCode: Int,
    ): Result {
        if ((code == generateKeyTransaction || code == importKeyTransaction) && reply != null && !reply.hasException()) {
            val raw = runCatching {
                data.enforceInterface(IKeystoreSecurityLevel.DESCRIPTOR)
                val keyDescriptor = data.readTypedObject(KeyDescriptor.CREATOR) ?: return@runCatching null
                val secondDescriptor = data.readTypedObject(KeyDescriptor.CREATOR)
                val isDelegatedAttestation = code == generateKeyTransaction && secondDescriptor != null
                // A successful hardware generation/import replaces this alias too. Retire
                // any previous service-owned key before publishing the new hardware reply.
                if (!cleanupKey(callingUid, keyDescriptor.alias))
                    return@runCatching null
                val metadata = reply.readTypedObject(KeyMetadata.CREATOR) ?: return@runCatching null
                val key = Key(callingUid, keyDescriptor.alias)
                if (isDelegatedAttestation) {
                    // Keep delegated attestation leaf/chain signed by the hardware ATTEST_KEY intact;
                    // overwriting with the keybox CA would break D1 child.verify(parent.publicKey).
                    skipLeafHacks[key] = true
                } else {
                    val chain =
                        with(CertificateUtils) {
                            val leaf = metadata.certificate?.toCertificate() ?: return@runCatching null
                            val rest = metadata.certificateChain?.toCertificates() ?: emptyList()
                            (listOf<Certificate>(leaf) + rest).toTypedArray()
                        }
                    val patched = CertificateHack.hackCertificateChain(chain, callingUid)
                    metadata.putCertificateChain(patched).getOrThrow()
                }
                metadata.authorizations = CertificateHack.patchAuthorizations(metadata.authorizations, callingUid)
                val response =
                    KeyEntryResponse().apply {
                        this.metadata = metadata
                        iSecurityLevel = original
                    }
                patchedResponses[key] = response
                metadata.key?.nspace?.let { nspace ->
                    if (nspace != 0L) keysByNspace[nspace] = key
                }
                Logger.i(
                    if (isDelegatedAttestation) {
                        "Preserved delegated key metadata code=$code uid=$callingUid alias=${keyDescriptor.alias}"
                    } else {
                        "Patched key metadata code=$code uid=$callingUid alias=${keyDescriptor.alias}"
                    }
                )
                typedReply(metadata)
            }
            val result = raw.onFailure { Logger.e("patch generateKey reply", it) }.getOrNull()
            if (result != null) return result
        }
        if (code == importKeyTransaction && reply != null && !reply.hasException()) {
            val raw = runCatching {
                data.enforceInterface(IKeystoreSecurityLevel.DESCRIPTOR)
                val keyDescriptor = data.readTypedObject(KeyDescriptor.CREATOR) ?: return@runCatching
                Logger.i(
                    "importKey succeeded, clearing generated state for uid=$callingUid alias=${keyDescriptor.alias}"
                )
                cleanupKey(callingUid, keyDescriptor.alias)
            }
            raw.onFailure { Logger.e("parse importKey request", it) }
        }
        return Skip
    }

    private fun storeGeneratedKey(
        callingUid: Int,
        keyDescriptor: KeyDescriptor,
        kgp: CertificateGen.KeyGenParameters,
        keyPair: KeyPair?,
        secretKey: javax.crypto.SecretKey?,
        chain: List<Certificate>?,
        skipLeafHack: Boolean,
        imported: Boolean = false,
    ): Result {
        val ownerIdentityFingerprint = PkgConfig.getPm()?.let {
            AndroidUtils.packageSigningIdentityFingerprint(it, callingUid)
        } ?: return errorReply(ResponseCode.SYSTEM_ERROR, "Unable to verify key owner identity")
        // The HAL's post-crypto wait finishes before keystore2 commits the new entry.
        // Keep the previous alias readable until this generation is ready to publish.
        val attested = kgp.attestationChallenge != null
        OperationLatency.after(when {
            imported && level == SecurityLevel.STRONGBOX -> OperationLatency.Kind.IMPORT_STRONGBOX
            imported -> OperationLatency.Kind.IMPORT
            kgp.algorithm == Algorithm.RSA && attested -> OperationLatency.Kind.KEY_GEN_RSA_ATTESTED
            kgp.algorithm == Algorithm.RSA -> OperationLatency.Kind.KEY_GEN_RSA_PLAIN
            level == SecurityLevel.STRONGBOX && attested -> OperationLatency.Kind.KEY_GEN_EC_STRONGBOX
            level == SecurityLevel.STRONGBOX -> OperationLatency.Kind.KEY_GEN_EC_STRONGBOX_PLAIN
            attested -> OperationLatency.Kind.KEY_GEN_EC_ATTESTED
            else -> OperationLatency.Kind.KEY_GEN_EC_PLAIN
        })
        val key = Key(callingUid, keyDescriptor.alias)
        val result = withKeyLock(key) {
            val previousNspace = keys[key]?.response?.metadata?.key?.nspace
                ?: patchedResponses[key]?.metadata?.key?.nspace
            keyDescriptor.nspace = secureRandom.nextLong()
            val response = buildResponse(chain, kgp, keyDescriptor, callingUid)
            val boot = bootIdentity()
            if (keyPair != null || secretKey != null) {
                val saved = PersistenceManager.saveKey(
                    callingUid, keyDescriptor.alias, level, skipLeafHack, keyDescriptor.nspace,
                    keyDescriptor.domain, keyPair, secretKey, chain, marshalKeyMetadata(response.metadata), kgp,
                    PersistenceManager.UseState(
                        kgp.usageCountLimit.takeIf { it > 0 },
                        kgp.maxUsesPerBoot.takeIf { it > 0 },
                        boot,
                    ),
                    ownerIdentityFingerprint,
                )
                if (!saved) return@withKeyLock null
            }
            keys[key]?.params?.let { oldParams ->
                if (!oldParams.usageTracker.initialized) {
                    syncTrackedUsage(oldParams, usageRemaining[key], perBootRemaining[key])
                }
            }
            previousNspace?.let { keysByNspace.remove(it, key) }
            patchedResponses.remove(key)
            grants.entries.removeIf { it.value.key == key }
            keys[key] = Info(keyPair, secretKey, response, kgp)
            keyPairs.remove(key)
            if (keyPair != null && chain != null) keyPairs[key] = keyPair to chain
            keysByNspace[keyDescriptor.nspace] = key
            if (kgp.usageCountLimit > 0) usageRemaining[key] = kgp.usageCountLimit else usageRemaining.remove(key)
            if (kgp.maxUsesPerBoot > 0) perBootRemaining[key] = kgp.maxUsesPerBoot else perBootRemaining.remove(key)
            syncTrackedUsage(kgp, usageRemaining[key], perBootRemaining[key])
            if (skipLeafHack) skipLeafHacks[key] = true else skipLeafHacks.remove(key)
            response
        } ?: return errorReply(ResponseCode.SYSTEM_ERROR, "Unable to persist generated key")
        return typedReply(result.metadata)
    }

    private fun buildResponse(
        chain: List<Certificate>?,
        params: CertificateGen.KeyGenParameters,
        descriptor: KeyDescriptor,
        callingUid: Int = 0,
    ): KeyEntryResponse {
        val response = KeyEntryResponse()
        val metadata = KeyMetadata()
        metadata.keySecurityLevel = level
        val createdAtMs = params.createdAtMs ?: System.currentTimeMillis().also { params.createdAtMs = it }
        metadata.modificationTimeMs = createdAtMs
        if (chain != null && chain.isNotEmpty()) {
            metadata.putCertificateChain(chain.toTypedArray()).getOrThrow()
        } else {
            metadata.certificate = null
            metadata.certificateChain = null
        }
        val d = KeyDescriptor()
        d.domain = 4
        d.nspace = descriptor.nspace
        d.alias = null
        metadata.key = d
        val authorizations = ArrayList<Authorization>()
        fun tee(tag: Int, value: KeyParameterValue) = authorizations.add(auth(tag, value, level))
        fun sw(tag: Int, value: KeyParameterValue) =
            authorizations.add(auth(tag, value, 0 /* SoftwareLevel.SOFTWARE */))

        tee(Tag.ALGORITHM, KeyParameterValue.algorithm(params.algorithm))
        for (i in params.purpose) tee(Tag.PURPOSE, KeyParameterValue.keyPurpose(i))
        for (i in params.blockMode) tee(Tag.BLOCK_MODE, KeyParameterValue.blockMode(i))
        for (i in params.digest) tee(Tag.DIGEST, KeyParameterValue.digest(i))
        for (i in params.padding) tee(Tag.PADDING, KeyParameterValue.paddingMode(i))
        for (i in params.mgfDigest) tee(Tag.RSA_OAEP_MGF_DIGEST, KeyParameterValue.digest(i))
        val effectiveKey = CertificateGen.effectiveKeySize(params)
        if (effectiveKey > 0) tee(Tag.KEY_SIZE, KeyParameterValue.integer(effectiveKey))

        if (params.algorithm == Algorithm.EC)
            tee(Tag.EC_CURVE, KeyParameterValue.ecCurve(params.ecCurve))
        params.rsaPublicExponent?.let { tee(Tag.RSA_PUBLIC_EXPONENT, KeyParameterValue.longInteger(it.toLong())) }

        if (params.noAuthRequired == true) tee(Tag.NO_AUTH_REQUIRED, KeyParameterValue.boolValue(true))
        tee(Tag.ORIGIN, KeyParameterValue.origin(params.origin ?: 0))
        tee(Tag.OS_VERSION, KeyParameterValue.integer(AndroidUtils.osVersion))

        if (AndroidUtils.patchLevel(callingUid) != AndroidUtils.DO_NOT_REPORT)
            tee(Tag.OS_PATCHLEVEL, KeyParameterValue.integer(AndroidUtils.patchLevel(callingUid)))
        if (AndroidUtils.vendorPatchLevelLong(callingUid) != AndroidUtils.DO_NOT_REPORT)
            tee(Tag.VENDOR_PATCHLEVEL, KeyParameterValue.integer(AndroidUtils.vendorPatchLevelLong(callingUid)))
        if (AndroidUtils.bootPatchLevelLong(callingUid) != AndroidUtils.DO_NOT_REPORT)
            tee(Tag.BOOT_PATCHLEVEL, KeyParameterValue.integer(AndroidUtils.bootPatchLevelLong(callingUid)))

        authorizations.add(auth(Tag.CREATION_DATETIME, KeyParameterValue.dateTime(createdAtMs), SecurityLevel.KEYSTORE))
        params.activeDateTime?.let { sw(Tag.ACTIVE_DATETIME, KeyParameterValue.dateTime(it)) }
        params.originationExpireDateTime?.let { sw(Tag.ORIGINATION_EXPIRE_DATETIME, KeyParameterValue.dateTime(it)) }
        params.usageExpireDateTime?.let { sw(Tag.USAGE_EXPIRE_DATETIME, KeyParameterValue.dateTime(it)) }
        if (params.usageCountLimit > 0) sw(Tag.USAGE_COUNT_LIMIT, KeyParameterValue.integer(params.usageCountLimit))
        params.unlockedDeviceRequired?.let { sw(Tag.UNLOCKED_DEVICE_REQUIRED, KeyParameterValue.boolValue(it)) }
        if (params.callerNonce == true) tee(Tag.CALLER_NONCE, KeyParameterValue.boolValue(true))
        sw(Tag.USER_ID, KeyParameterValue.integer(callingUid / 100000))

        metadata.authorizations = authorizations.toTypedArray<Authorization>()
        response.metadata = metadata
        response.iSecurityLevel = original
        return response
    }

    private fun auth(tag: Int, value: KeyParameterValue, secLevel: Int): Authorization =
        Authorization().apply {
            keyParameter =
                KeyParameter().apply {
                    this.tag = tag
                    this.value = value
                }
            securityLevel = secLevel
        }

    fun loadPersistedKeys() {
        PersistenceManager.loadAll { uid ->
            PkgConfig.getPm()?.let { AndroidUtils.packageSigningIdentityFingerprint(it, uid) }
        }
            .filter { it.securityLevel == level }
            .forEach { pk ->
                val raw = runCatching {
                    val descriptor =
                        KeyDescriptor().apply {
                            domain = pk.domain
                            nspace = pk.nspace
                            alias = pk.alias
                        }
                    val metadata = pk.metadataBytes?.let { unmarshalKeyMetadata(it) }
                    val response =
                        if (metadata != null) {
                            if (pk.params.createdAtMs == null) {
                                val createdAt = metadata.authorizations
                                    ?.firstOrNull { it.keyParameter?.tag == Tag.CREATION_DATETIME }
                                    ?.keyParameter?.value?.dateTime
                                if (createdAt != null && createdAt in 0..MAX_PLAUSIBLE_TIMESTAMP_MS) {
                                    pk.params.createdAtMs = createdAt
                                }
                            }
                            metadata.modificationTimeMs = normalizeModificationTime(metadata.modificationTimeMs)
                            KeyEntryResponse().apply {
                                this.metadata = metadata
                                iSecurityLevel = original
                            }
                        } else {
                            buildResponse(pk.chain, pk.params, descriptor, pk.uid)
                        }
                    val key = Key(pk.uid, pk.alias)
                    val restored = withKeyLock(key) {
                        if (pk.params.usageCountLimit > 0 && (pk.useState?.lifetimeRemaining ?: 0) <= 0) {
                            PersistenceManager.deleteKey(pk.uid, pk.alias)
                            return@withKeyLock false
                        }
                        keys[key] = Info(pk.keyPair, pk.secretKey, response, pk.params)
                        if (pk.keyPair != null) keyPairs[key] = Pair(pk.keyPair, pk.chain) else keyPairs.remove(key)
                        if (pk.nspace != 0L) keysByNspace[pk.nspace] = key
                        if (pk.skipLeafHack) skipLeafHacks[key] = true else skipLeafHacks.remove(key)
                        pk.useState?.let { state ->
                            if (pk.params.usageCountLimit > 0) usageRemaining[key] = state.lifetimeRemaining ?: 0
                            if (pk.params.maxUsesPerBoot > 0) {
                                perBootRemaining[key] = if (state.bootIdentity == bootIdentity()) state.perBootRemaining ?: 0 else pk.params.maxUsesPerBoot
                            }
                        }
                        syncTrackedUsage(pk.params, usageRemaining[key], perBootRemaining[key])
                        if (pk.ownerIdentityFingerprint != null) {
                            val normalized = metadata?.let { marshalKeyMetadata(it) }
                            val state = currentUseState(key, pk.params)
                            if (normalized != null && (pk.useState?.bootIdentity != bootIdentity() || pk.params.createdAtMs != null)) {
                                PersistenceManager.saveKey(
                                    pk.uid, pk.alias, level, pk.skipLeafHack, pk.nspace, pk.domain,
                                    pk.keyPair, pk.secretKey, pk.chain, normalized, pk.params, state,
                                    pk.ownerIdentityFingerprint,
                                )
                            }
                        }
                        true
                    }
                    if (restored) {
                        Logger.i("Restored persisted key uid=${pk.uid} alias=${pk.alias}")
                    } else {
                        Logger.i("Retired exhausted persisted key uid=${pk.uid} alias=${pk.alias}")
                    }
                }
                raw.onFailure { Logger.e("Failed to restore persisted key uid=${pk.uid} alias=${pk.alias}", it) }
            }
    }

    private fun marshalKeyMetadata(metadata: KeyMetadata): ByteArray? {
        val raw = runCatching {
            val p = Parcel.obtain()
            try {
                p.writeTypedObject(metadata, 0)
                p.marshall()
            } finally {
                p.recycle()
            }
        }
        return raw.getOrNull()
    }

    private fun unmarshalKeyMetadata(bytes: ByteArray): KeyMetadata? {
        val raw = runCatching {
            val p = Parcel.obtain()
            try {
                p.unmarshall(bytes, 0, bytes.size)
                p.setDataPosition(0)
                p.readTypedObject(KeyMetadata.CREATOR)
            } finally {
                p.recycle()
            }
        }
        return raw.getOrNull()
    }
}
