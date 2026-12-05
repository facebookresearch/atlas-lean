/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Examples.Toy

/-!
# Fizz: conformance instances and kernel-checked counterexamples
-/

namespace HkdfTest

open Hkdf
open scoped Hkdf

/-- Fizz `Hkdf::expand` agrees with RFC 5869 on a two-block output. -/
theorem fizz_expand_two_blocks :
    Model.Fizz.expand toy256 (zeros 32) [0xAA] 33 =
      (Spec.expand toy256 (zeros 32) [0xAA] 33).mapError (fun _ => .error "Output too long") := by
  decide

/-- Fizz aborts on a 33-octet PRK; RFC 5869 accepts it ("at least HashLen octets"). -/
theorem fizz_long_prk :
    Model.Fizz.expand toy256 (zeros 33) [] 32 = .error (.check "extractedKey.size() == hlen") ∧
      ∃ okm, Spec.expand toy256 (zeros 33) [] 32 = .ok okm := by
  refine ⟨by decide, _, Spec.expand_eq_value (by decide) _ _⟩

open Hkdf.Spec.Hpke Hkdf.Model.Fizz.Hpke in
/-- The A.4 suite through Fizz ECH's DHKEM wiring: a 64-octet KEM shared secret where
RFC 9180 derives 32. -/
theorem ech_A4_shared_secret_length (G : DhGroup Unit Unit) (dh ctx : Bytes) :
    ∃ a b, (DHKEM.mk .p256 (Hkdf.v1 (callerDhkemHash toyFamily .p256 .sha512)) G).extractAndExpand dh ctx = .ok a ∧
      extractAndExpand toyFamily .p256 dh ctx = .ok b ∧ a.length ≠ b.length :=
  Relation.Fizz.Hpke.caller_dhkem_diverges toyFamily_wf (by decide) (by decide) G dh ctx

open Hkdf.Spec.Hpke Hkdf.Model.Fizz.Hpke in
/-- A toy DHKEM for concrete runs: `dh sk pk = sk ++ pk`; the public key and its encoding are
the key itself. -/
def toyDhkem : DHKEM Bytes Bytes := ⟨.x25519, Hkdf.v1 toyFamily.sha256, ⟨fun sk pk => sk ++ pk, id, id⟩⟩

open Hkdf.Spec.Hpke Hkdf.Model.Fizz.Hpke in
/-- `setupWithDecap` in PSK mode without a PSK runs in Fizz; RFC 9180 raises. -/
theorem psk_without_psk (info : Bytes) :
    (∃ c, setupWithDecap .psk toyDhkem [1] [2] [2] none info none
      (Suite.id ⟨.x25519, .sha256, .aes128gcm⟩) 16 12 (Hkdf.v1 toyFamily.sha256) 0 = .ok c) ∧
      Spec.Hpke.keySchedule toyFamily ⟨.x25519, .sha256, .aes128gcm⟩ .psk
        ((toyDhkem.decap [1] [2] [2]).toOption.getD []) info [] [] = .error .missingPsk :=
  Relation.Fizz.Hpke.psk_mode_without_psk toyFamily_wf ⟨.x25519, .sha256, .aes128gcm⟩ toyDhkem none
    rfl info

open Hkdf.Model.Fizz.Hpke in
/-- Fizz's counter: `2^64 - 3` still increments, `2^64 - 2` refuses. -/
theorem fizz_seq_edges :
    incrementSeq (UInt64.ofNat (2 ^ 64 - 3)) = .ok (UInt64.ofNat (2 ^ 64 - 2)) ∧
      incrementSeq (UInt64.ofNat (2 ^ 64 - 2)) =
        .error (.error "MessageLimitReachedError: When incrementing seqNum") := by
  decide

open Hkdf.Model.Fizz.Hpke in
/-- `createIV` on a 12-octet IV with sequence number 1. -/
theorem createIV_example :
    createIV 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] := by
  decide

open Hkdf.Model.Fizz.Hpke in
/-- Three seals use three distinct nonces. -/
theorem three_seals :
    sealNonces [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 =
      .ok [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]] := by
  decide

end HkdfTest
