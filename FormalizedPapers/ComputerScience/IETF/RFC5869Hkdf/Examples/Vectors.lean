/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Examples.Toy

/-!
# RFC examples and boundaries (RFC 5869, 2104, 9180, 9345, 9261)

Structural facts the RFC test vectors fix independently of the hash: block counts, the
`255 * HashLen` boundary, the zero-length salt, and the exact octet layouts of RFC 9180
labels and suite identifiers; then the RFC 9345 §4 field ranges and the RFC 9261 §5.2
CertificateVerify message.
-/

namespace HkdfTest

open Hkdf Hkdf.Spec
open scoped Hkdf

/-! ## RFC 5869 Appendix A: number of blocks `N = ceil(L / HashLen)` -/

/-- A.1-A.3 (SHA-256, `L = 42, 82, 42`) and A.4-A.7 (SHA-1, `L = 42, 82, 42, 42`). -/
theorem appendixA_blocks :
    ceilDiv 42 32 = 2 ∧ ceilDiv 82 32 = 3 ∧ ceilDiv 42 20 = 3 ∧ ceilDiv 82 20 = 5 := by decide

/-- SHA-256's bound: 8160 octets use counters 1..255; 8161 is an error. -/
theorem sha256_bound : ceilDiv 8160 32 = 255 ∧ 255 * 32 = 8160 := by decide

theorem expand_boundary (prk info : Bytes) :
    (∃ okm, expand toy256 prk info 8160 = .ok okm) ∧
      expand toy256 prk info 8161 = .error .outputTooLong := by
  refine ⟨⟨_, expand_eq_value (by decide) prk info⟩, ?_⟩
  simp [expand, toy256, toy]

/-- `L = 0` gives the empty string. -/
theorem expand_zero (prk info : Bytes) : expand toy256 prk info 0 = .ok [] := by
  simp [expand, ceilDiv_zero, blocks, blocksFrom]

/-- A.3: a zero-length salt is the default salt. -/
theorem appendixA3_salt (ikm : Bytes) : extract toy256 (some []) ikm = extract toy256 none ikm :=
  extract_nil_eq_none (toy_wf (by decide) (by decide)) ikm

/-- RFC 2104: the pads. -/
theorem pads : ipad 2 = [0x36, 0x36] ∧ opad 2 = [0x5c, 0x5c] := by decide

/-- A two-block Expand on the stand-in hash: `T(2)` chains `T(1)` and counter `0x02`. -/
theorem expand_two_blocks :
    expand toy256 (zeros 32) [0xAA] 33 =
      .ok ((hmac toy256 (zeros 32) [0xAA, 0x01] ++
        hmac toy256 (zeros 32) (hmac toy256 (zeros 32) [0xAA, 0x01] ++ [0xAA, 0x02])).take 33) := by
  decide

/-! ## RFC 9180 layouts -/

open Hkdf.Spec.Hpke in
/-- A.1 suite `suite_id`: `"HPKE"`, `0x0020`, `0x0001`, `0x0001`. -/
theorem suiteId_A1 :
    Suite.id ⟨.x25519, .sha256, .aes128gcm⟩ = [0x48, 0x50, 0x4b, 0x45, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01] := by
  decide +kernel

open Hkdf.Spec.Hpke in
/-- A.4 suite `suite_id`: DHKEM(P-256, HKDF-SHA256) `0x0010`, HKDF-SHA512 `0x0003`. -/
theorem suiteId_A4 :
    Suite.id ⟨.p256, .sha512, .aes128gcm⟩ = [0x48, 0x50, 0x4b, 0x45, 0x00, 0x10, 0x00, 0x03, 0x00, 0x01] := by
  decide +kernel

open Hkdf.Spec.Hpke in
/-- DHKEM(X25519, HKDF-SHA256) `suite_id`: `"KEM"`, `0x0020`. -/
theorem kemSuiteId_x25519 : kemSuiteId .x25519 = [0x4b, 0x45, 0x4d, 0x00, 0x20] := by decide +kernel

open Hkdf.Spec.Hpke in
/-- `labeled_info` for `key` with `Nk = 16` starts with `I2OSP(16, 2)` and `"HPKE-v1"`. -/
theorem labeledInfo_prefix (sid ctx : Bytes) :
    labeledInfo sid (utf8 "key") ctx 16 =
      [0x00, 0x10, 0x48, 0x50, 0x4b, 0x45, 0x2d, 0x76, 0x31] ++ sid ++ utf8 "key" ++ ctx := by
  have : be 16 2 ++ versionLabel = [0x00, 0x10, 0x48, 0x50, 0x4b, 0x45, 0x2d, 0x76, 0x31] := by
    decide +kernel
  simp only [labeledInfo, this]

open Hkdf.Spec.Hpke in
/-- I2OSP(L, 2) fails from `2^16` on. -/
theorem i2osp_bound : i2osp 65535 2 = some [0xff, 0xff] ∧ i2osp 65536 2 = none := by decide

open Hkdf.Spec.Hpke in
/-- §5.1 `VerifyPSKInputs` on every mode with and without a PSK. -/
theorem verifyPskInputs_table :
    verifyPskInputs .base [] [] = .ok () ∧ verifyPskInputs .auth [] [] = .ok () ∧
      verifyPskInputs .psk [1] [2] = .ok () ∧ verifyPskInputs .authPsk [1] [2] = .ok () ∧
      verifyPskInputs .psk [] [] = .error .missingPsk ∧
      verifyPskInputs .base [1] [2] = .error .pskNotNeeded ∧
      verifyPskInputs .psk [1] [] = .error .inconsistentPsk := by
  decide

open Hkdf.Spec.Hpke in
/-- §5.2: `ComputeNonce` XORs the sequence number into the last octets. -/
theorem computeNonce_example :
    computeNonce ⟨[], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], 257, []⟩ 12 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11 ^^^ 1, 12 ^^^ 1] := by
  decide

open Hkdf.Spec.Hpke in
/-- §5.2: with `Nn = 1`, sequence number 254 is the last; 255 raises. -/
theorem incrementSeq_limit :
    (incrementSeq 1 ⟨[], [0], 254, []⟩).toOption.map (·.seq) = some 255 ∧
      incrementSeq 1 ⟨[], [0], 255, []⟩ = .error .messageLimitReached := by
  decide

/-! ## RFC 9345 §4 field ranges -/

open Hkdf.Spec.DelegatedCredential in
/-- A well-formed credential: `valid_time` 3600, `ecdsa_secp256r1_sha256` (0x0403) as both
schemes, a one-octet key and a one-octet signature. -/
def wfDc : DelegatedCredential := ⟨⟨3600, 0x0403, [0x30]⟩, 0x0403, [0x01]⟩

open Hkdf.Spec.DelegatedCredential in
/-- A peer for which `wfDc` passes every §4.1.3 check. -/
def wfPeer : Peer := ⟨0, 0, 86400 * 365, 0x0403, [0x0403], [0x0403], true, true, true⟩

open Hkdf.Spec.DelegatedCredential in
/-- A well-formed credential is accepted, and its encoding decodes back to it. -/
theorem dc_wellFormed_accepted :
    wfDc.WellFormed ∧ validate wfDc wfPeer = .ok () ∧ DelegatedCredential.decode? wfDc.encode = some wfDc := by
  decide

open Hkdf.Spec.DelegatedCredential in
/-- An empty `ASN1_subjectPublicKeyInfo` (below `<1..2^24-1>`) and an empty signature (below
`<1..2^16-1>`) are rejected with `decode_error`. -/
theorem dc_empty_vectors_rejected :
    validate ⟨⟨3600, 0x0403, []⟩, 0x0403, [0x01]⟩ wfPeer = .error .decodeError ∧
      validate ⟨⟨3600, 0x0403, [0x30]⟩, 0x0403, []⟩ wfPeer = .error .decodeError := by
  decide

open Hkdf.Spec.DelegatedCredential in
/-- A `valid_time` beyond `uint32` is rejected with `decode_error`. Unchecked, `2^32 + 3600` would
pass: `be` keeps `valid_time mod 2^32`, so it encodes exactly as `wfDc`'s 3600, and with a
notBefore of `-2^32` it passes the §4.1.3 time checks. -/
theorem dc_valid_time_out_of_range_rejected :
    validate ⟨⟨2 ^ 32, 0x0403, [0x30]⟩, 0x0403, [0x01]⟩ wfPeer = .error .decodeError ∧
      (⟨⟨2 ^ 32 + 3600, 0x0403, [0x30]⟩, 0x0403, [0x01]⟩ : DelegatedCredential).encode = wfDc.encode ∧
      timeValid ⟨⟨2 ^ 32 + 3600, 0x0403, [0x30]⟩, 0x0403, [0x01]⟩ { wfPeer with notBefore := -(2 ^ 32) } ∧
      validate ⟨⟨2 ^ 32 + 3600, 0x0403, [0x30]⟩, 0x0403, [0x01]⟩ { wfPeer with notBefore := -(2 ^ 32) } =
        .error .decodeError := by
  decide

/-! ## RFC 9261 §5.2 CertificateVerify message -/

open Hkdf.Spec.ExportedAuthenticator in
/-- The encoded CertificateVerify that Finished hashes: type 15, body length 6,
`ecdsa_secp256r1_sha256`, signature length 2, then the signature. It decodes back, and it is not
the bare signature. -/
theorem certificateVerify_layout :
    certificateVerifyMsg 0x0403 [0xAA, 0xBB] = [15, 0, 0, 6, 0x04, 0x03, 0, 2, 0xAA, 0xBB] ∧
      certificateVerifyMsg? [15, 0, 0, 6, 0x04, 0x03, 0, 2, 0xAA, 0xBB] = some (0x0403, [0xAA, 0xBB]) ∧
      (⟨[], 1, 0x0403, [0xAA, 0xBB], [], []⟩ : Received).certificateVerify ≠ [0xAA, 0xBB] := by
  decide

end HkdfTest
