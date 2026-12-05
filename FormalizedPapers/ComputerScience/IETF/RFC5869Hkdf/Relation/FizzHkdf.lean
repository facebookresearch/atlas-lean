/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Model.FizzHkdf

/-!
# Fizz HMAC and HKDF against RFC 2104 and RFC 5869

On Fizz's hashes (`0 < B ≤ 128`), with hasher operations that succeed (the model's
assumption), `hmac` is RFC 2104 HMAC, `extract` is HKDF-Extract and `expand` is HKDF-Expand
with the same error condition. One difference is a narrower domain:
`expand` aborts on a `PRK` longer than `HashLen`, which RFC 5869 allows.
-/

namespace Hkdf.Relation.Fizz

open Hkdf.Model.Fizz

theorem zipWith_xor_comm (a b : Bytes) :
    List.zipWith (· ^^^ ·) a b = List.zipWith (· ^^^ ·) b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [UInt8.xor_comm x y, ih]

theorem overwrite_zeros {B : Nat} {k : Bytes} : overwrite (zeros B) k = k ++ zeros (B - k.length) := by
  simp [overwrite, zeros, List.drop_replicate]

/-- Fizz `hmac` is RFC 2104 HMAC (for a hasher whose operations succeed). -/
theorem hmac_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (k m : Bytes) :
    Model.Fizz.hmac h k m = .ok (Spec.hmac h k m) := by
  have hB0 : h.B ≠ 0 := by have := hw.pos; have := hw.le; omega
  have hB1 : ¬ kHashMaxBlockSize < h.B := by omega
  simp only [Model.Fizz.hmac, hB0, hB1, ↓reduceIte, Spec.hmac, Spec.blockKey, Spec.ipad, Spec.opad,
    xorBytes]
  have htake : ∀ x, (h.H x).take h.L = h.H x := fun x => List.take_of_length_le (Nat.le_of_eq (hw.len x))
  by_cases hk : h.B < k.length <;>
    simp only [hk, ↓reduceIte, htake, overwrite_zeros, zipWith_xor_comm (List.replicate h.B _)]

/-- `Hkdf::extract` is HKDF-Extract with the salt as given (empty or not). -/
theorem extract_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (salt ikm : Bytes) :
    extract h salt ikm = .ok (Spec.extract h (some salt) ikm) := by
  simp only [extract, Spec.extract, Option.getD_some]
  rw [hmac_eq hw hB]
  cases salt with
  | nil => simp [Spec.hmac_zeros_eq_nil hw.le]
  | cons _ _ => rfl

theorem expandRounds_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (prk info : Bytes) :
    ∀ (n : Nat) (prev : Bytes) (r : Nat),
      expandRounds h prk info n prev r = .ok (Spec.blocksFrom h prk info n prev r)
  | 0, _, _ => rfl
  | n + 1, prev, r => by
    simp only [expandRounds, hmac_eq hw hB, expandRounds_eq hw hB prk info n, Spec.blocksFrom]
    rfl

/-- `Hkdf::expand` is HKDF-Expand on a `HashLen`-octet `PRK`, error for error. -/
theorem expand_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) {prk : Bytes}
    (hp : prk.length = h.L) (info : Bytes) (L : Nat) :
    expand h prk info L =
      (Spec.expand h prk info L).mapError (fun _ => Failure.error "Output too long") := by
  unfold expand Spec.expand
  simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases hL : 255 * h.L < L
  · simp [hL, Except.mapError]
  · simp only [hL, ↓reduceIte]
    by_cases h0 : L = 0
    · subst h0
      simp [ceilDiv_zero, Spec.blocks, Spec.blocksFrom, Except.mapError]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < ceilDiv L h.L := ceilDiv_pos hw.pos (by omega)
      obtain ⟨n, hn⟩ : ∃ n, ceilDiv L h.L = n + 1 := ⟨ceilDiv L h.L - 1, by omega⟩
      have hn' : (L + h.L - 1) / h.L - 1 = n := by unfold ceilDiv at hn; omega
      have h1 : UInt8.ofNat 1 = 1 := rfl
      rw [hn', hn, hmac_eq hw hB]
      simp only [expandRounds_eq hw hB, Spec.blocks, Spec.blocksFrom, Except.mapError, bind,
        Except.bind, pure, Except.pure, List.nil_append, h1]

/-- Domain narrowing: RFC 5869 accepts a `PRK` of at least `HashLen` octets; Fizz aborts on
any other length (`FIZZ_CHECK_EQ`). Every Fizz caller passes a `HashLen`-octet secret. -/
theorem expand_aborts_on_long_prk (h : HashFn) {prk : Bytes} (hp : prk.length ≠ h.L) (info : Bytes)
    (L : Nat) : expand h prk info L = .error (.check "extractedKey.size() == hlen") := by
  simp [expand, hp]

/-- `Hkdf::hkdf` is HKDF with the salt as given. -/
theorem hkdf_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (ikm salt info : Bytes)
    (L : Nat) :
    Model.Fizz.hkdf h ikm salt info L =
      (Spec.hkdf h (some salt) ikm info L).mapError (fun _ => Failure.error "Output too long") := by
  simp only [Model.Fizz.hkdf, extract_eq hw hB, Spec.hkdf]
  exact expand_eq hw hB (Spec.length_extract hw _ _) info L

end Hkdf.Relation.Fizz
