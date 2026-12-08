/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Model.Initial

/-!
# Relation: Initial secrets, key update secrets and the Retry Integrity Tag

For every opaque HKDF, mvfst derives the Initial keys from exactly the RFC 9001 inputs for QUIC
version 1 and the mvfst versions that share its salt, and the key update secret from the RFC
inputs for every well-formed traffic secret. Its Retry Integrity Tag uses the RFC 9001 key,
nonce and pseudo-packet for QUIC version 1; its private aliases use the draft-29 Retry key.
mvfst does not implement QUIC version 2 (RFC 9369): the version is not an enumerator or a
supported version.
-/

namespace Quic9002.Relation

open Quic9002.Spec (Hkdf Keys Side Seal)
open Quic9002.Mvfst

/-- Fizz's HKDF label encoding equals the spec's for every length, label and context, so it is
the TLS 1.3 `HkdfLabel` on TLS's domain (see `Spec.hkdfLabel`). Fizz's checked conversion
throws when an encoded label or context is longer than 255 bytes, where both Lean encoders
wrap; neither enforces TLS's minimum label length. Every QUIC label is inside the domain. -/
theorem encodeHkdfLabel_eq (length : UInt16) (label context : List UInt8) :
    encodeHkdfLabel length label context kHkdfLabelPrefix = Spec.hkdfLabel length label context :=
  rfl

/-- Fizz's `expandLabel` is `HKDF-Expand-Label`. -/
theorem expandLabel_eq (H : Hkdf) (secret label context : List UInt8) (length : UInt16) :
    expandLabel H secret label context length = H.expandLabel secret label context length :=
  rfl

/-- The versions whose Initial salt is version 1's. A server accepts `mvfstPriming` only
when priming is enabled (`QuicServerWorker::maybeSendVersionNegotiationPacketOrDrop`). -/
def V1Salt (v : UInt32) : Prop :=
  v = QuicVersion.quicV1 ∨ v = QuicVersion.quicV1Alias ∨ v = QuicVersion.quicV1Alias2 ∨
    v = QuicVersion.mvfstPriming

theorem getQuicVersionSalt_v1 (v : UInt32) (hv : V1Salt v) :
    getQuicVersionSalt v = Spec.v1.salt := by
  rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- **Initial keys.** For every HKDF, client Destination Connection ID and side, mvfst's
Initial key, IV and header protection key are RFC 9001 §5.2's for each version in
`V1Salt`, QUIC version 1 included. -/
theorem initialKeys_eq_spec (H : Hkdf) (dcid : List UInt8) (side : Side) (v : UInt32)
    (hv : V1Salt v) :
    initialKeys H dcid v side = Spec.initialKeys H Spec.v1 dcid side := by
  have hs := getQuicVersionSalt_v1 v hv
  cases side <;>
    simp only [initialKeys, makeInitialAead, makePacketNumberCipherKey,
      makeInitialTrafficSecret, hs, Spec.initialKeys, Spec.packetKeys, Spec.initialSecret,
      Spec.Side.label, expandLabel_eq] <;> rfl

/-- QUIC version 1 is the version whose constants RFC 9001 defines. -/
theorem params_quicV1 : Spec.params QuicVersion.quicV1 = some Spec.v1 := by decide

/-- **Key update secret.** mvfst requests `secret.size()` bytes; for a traffic secret of
`Hash.length` bytes (every TLS 1.3 traffic secret) that is RFC 9001 §6.1's `secret_<n+1>`. -/
theorem getNextTrafficSecret_eq (H : Hkdf) (hashLength : Nat) (secret : List UInt8)
    (h : secret.length = hashLength) :
    getNextTrafficSecret H secret = Spec.nextSecret H Spec.v1 hashLength secret := by
  subst h; rfl

/-- **Retry pseudo-packet.** `PseudoRetryPacketBuilder` produces Figure 8 for every first
byte, connection IDs, version and token. -/
theorem pseudoRetryPacket_eq (initialByte : UInt8) (scid dcid odcid : List UInt8)
    (version : UInt32) (token : List UInt8) :
    pseudoRetryPacket initialByte scid dcid odcid version token =
      Spec.retryPseudoPacket odcid (Spec.retryWithoutTag initialByte version dcid scid token) := by
  simp only [pseudoRetryPacket, Spec.retryPseudoPacket, Spec.retryWithoutTag,
    List.append_assoc, List.cons_append, List.nil_append]

/-- The Retry first byte mvfst writes is `0xf0`: Header Form 1, Fixed Bit 1, Long Packet
Type 3 (Retry in version 1), unused bits 0. -/
theorem retryInitialByte_eq : retryInitialByte = 0xf0 := by decide

/-- Fizz's per-packet nonce for sequence number 0 is the Retry nonce itself. -/
theorem createIV_retry (v : UInt32) : createIV 0 (retryPacketNonce v) = retryPacketNonce v := by
  unfold retryPacketNonce; split <;> decide

/-- **Retry Integrity Tag.** For QUIC version 1 the tag is RFC 9001 §5.8's AEAD call (key,
nonce, associated data, empty plaintext), for every AEAD and pseudo-packet. -/
theorem getRetryIntegrityTag_v1 (aeadSeal : Seal) (pseudo : List UInt8) :
    getRetryIntegrityTag aeadSeal QuicVersion.quicV1 pseudo =
      Spec.retryIntegrityTag aeadSeal Spec.v1 pseudo := by
  simp only [getRetryIntegrityTag, createIV_retry, Spec.retryIntegrityTag]
  rfl

/-- **QUIC version 2 is not implemented.** `0x6b3343cf` is neither an enumerator nor a
supported version; the salt and Retry key lookups would fall to their draft defaults if a
version 2 packet ever reached them. -/
theorem version2_unsupported :
    supportedVersions.all (fun v => decide (v ≠ Spec.version2)) = true ∧
      QuicVersion.all.all (fun v => decide (v ≠ Spec.version2)) = true ∧
      getQuicVersionSalt Spec.version2 ≠ Spec.v2.salt ∧
      retryPacketKey Spec.version2 ≠ Spec.v2.retryKey := by
  decide

/-- The version 1 aliases (mvfst-private versions, outside the RFCs) take version 1's
Initial salt but the draft-29 Retry key; mvfst clients and servers agree on both. -/
theorem v1Alias_retry_key :
    getQuicVersionSalt QuicVersion.quicV1Alias = Spec.v1.salt ∧
      retryPacketKey QuicVersion.quicV1Alias ≠ Spec.v1.retryKey := by
  decide

end Quic9002.Relation
