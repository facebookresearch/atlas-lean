/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.MLKEM.Compression
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Half-modulus bit decoding

For `q = 2^w` with `w ≥ 1`, a bit is encoded at `0` or `q/2` in `ZMod q`. We use
one-bit coefficient compression as the decoder, with its half-open interval `[q/4, 3q/4)`
for output `1`. We prove correctness for signed integer errors with `4 * |e| < q` and give
an XOR description of the decoder on all residues, padding to two bits at width one.
For a finite set of indices, if all selected integer errors have absolute value at most `B`,
the absolute value of their sum is at most the cardinality times `B`.

## References

* Oded Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Journal of the ACM 56(6) (2009), article 34, §5, decryption and the proof of Lemma 5.1.
* Chris Peikert, *A Decade of Lattice Cryptography*, Foundations and Trends in Theoretical
  Computer Science 10(4) (2016), pp. 283–424, §5.2.1, Eq. (5.2.2) and the following error bound.

The result here is the deterministic, power-of-two modulus version of the rounding step,
with an explicit tie convention; it does not address decryption probabilities.
-/

public section

namespace Cslib.Crypto.PublicKey.Lattice

open Cslib.Crypto.PublicKey.MLKEM
open scoped BigOperators

private theorem compress_bit_eq_ite {q : ℕ} [NeZero q] (x : ZMod q) :
    (coefficientCompression q 1).1 x =
      if q ≤ 4 * x.val ∧ 4 * x.val < 3 * q then (1 : ZMod 2) else 0 := by
  have hq : (0 : ℚ) < q := by exact_mod_cast NeZero.pos q
  have hx : (x.val : ℚ) < q := by exact_mod_cast ZMod.val_lt x
  have hx₀ : (0 : ℚ) ≤ x.val := Nat.cast_nonneg _
  by_cases hlo : q ≤ 4 * x.val
  · have hl : (q : ℚ) ≤ 4 * x.val := by exact_mod_cast hlo
    by_cases hhi : 4 * x.val < 3 * q
    · have hh : (4 : ℚ) * x.val < 3 * q := by exact_mod_cast hhi
      rw [ite_eq_left ⟨hlo, hhi⟩]
      apply compress_eq_of_mem_Ico (k := 1)
      exact ⟨(le_div_iff₀ hq).2 (by linarith), (div_lt_iff₀ hq).2 (by linarith)⟩
    · have hh : (3 : ℚ) * q ≤ 4 * x.val := by exact_mod_cast Nat.le_of_not_gt hhi
      rw [ite_eq_right (fun h ↦ hhi h.2)]
      have h : (2 : ℚ) ^ 1 * x.val / q ∈ Set.Ico ((2 : ℚ) - 1 / 2) (2 + 1 / 2) :=
        ⟨(le_div_iff₀ hq).2 (by linarith), (div_lt_iff₀ hq).2 (by linarith)⟩
      exact (compress_eq_of_mem_Ico (k := 2) h).trans (by decide)
  · have hl : (4 : ℚ) * x.val < q := by exact_mod_cast Nat.lt_of_not_ge hlo
    rw [ite_eq_right (fun h ↦ hlo h.1)]
    apply compress_eq_of_mem_Ico (k := 0)
    exact ⟨(le_div_iff₀ hq).2 (by linarith), (div_lt_iff₀ hq).2 (by linarith)⟩

private theorem compress_bit_add_error {q half : ℕ} [NeZero q] (hhalf : 2 * half = q)
    (b : Bool) (e : ℤ) (he : 4 * |e| < (q : ℤ)) :
    (coefficientCompression q 1).1 (((b.toNat * half : ℕ) : ZMod q) + (e : ZMod q)) =
      (b.toNat : ZMod 2) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hm : (2 : ℤ) * half = q := by exact_mod_cast hhalf
  have he₁ : -(q : ℤ) < 4 * e := by have := neg_le_abs e; omega
  have he₂ : 4 * e < (q : ℤ) := by have := le_abs_self e; omega
  cases b
  · simp only [Bool.toNat_false, zero_mul, Nat.cast_zero, zero_add, compress_bit_eq_ite]
    have hv := ZMod.val_intCast (n := q) e
    by_cases hn : 0 ≤ e
    · rw [Int.emod_eq_of_lt hn (by omega)] at hv
      rw [ite_eq_right (by omega)]
    · have hw : (e + q) % (q : ℤ) = e % q := by simp
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hw
      rw [← hw] at hv
      rw [ite_eq_right (by omega)]
  · simp only [Bool.toNat_true, one_mul, Nat.cast_one]
    rw [← Int.cast_natCast, ← Int.cast_add, compress_bit_eq_ite]
    have hv := ZMod.val_intCast (n := q) ((half : ℤ) + e)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hv
    rw [ite_eq_left (by omega)]

private theorem compress_bit_eq_xor {w : ℕ} (hw : 1 ≤ w) (x : ZMod (2 ^ w)) :
    (coefficientCompression (2 ^ w) 1).1 x =
      ((x.val.testBit (max 2 w - 1) ^^ x.val.testBit (max 2 w - 2)).toNat : ZMod 2) := by
  rw [compress_bit_eq_ite]
  have hx := ZMod.val_lt x
  rcases w with _ | _ | k
  · omega
  · change x.val < 2 at hx
    change (if 2 ≤ 4 * x.val ∧ 4 * x.val < 6 then (1 : ZMod 2) else 0) =
      ((x.val.testBit 1 ^^ x.val.testBit 0).toNat : ZMod 2)
    generalize x.val = r at hx ⊢
    interval_cases r <;> decide
  · have hq : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by
      rw [pow_add, Nat.mul_comm]
      rfl
    have hk : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    have hj : x.val / 2 ^ k < 4 := (Nat.div_lt_iff_lt_mul hk).2 (hq ▸ hx)
    have hlo : (2 : ℕ) ^ (k + 2) ≤ 4 * x.val ↔ 1 ≤ x.val / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le hk, one_mul]
      omega
    have hhi : 4 * x.val < 3 * 2 ^ (k + 2) ↔ x.val / 2 ^ k < 3 := by
      rw [Nat.div_lt_iff_lt_mul hk]
      omega
    have htop : x.val.testBit (max 2 (k + 2) - 1) = (x.val / 2 ^ k).testBit 1 := by
      rw [Nat.testBit_div_two_pow, show max 2 (k + 2) - 1 = 1 + k by omega]
    have hnext : x.val.testBit (max 2 (k + 2) - 2) = (x.val / 2 ^ k).testBit 0 := by
      rw [Nat.testBit_div_two_pow, show max 2 (k + 2) - 2 = 0 + k by omega]
    simp only [hlo, hhi, htop, hnext]
    generalize x.val / 2 ^ k = j at hj ⊢
    interval_cases j <;> decide

/-- **Half-modulus decoding and the subset-sum noise bound.** Let `q = 2^w` with `w ≥ 1`.
One-bit coefficient compression sends a residue with canonical representative `r` to `1`
for `q ≤ 4r < 3q`, and to `0` otherwise. Encoding a bit `b` as `b * 2^(w-1)` modulo `q`,
adding any integer error `e` modulo `q` with `4 * |e| < q`, and decoding returns `b`.
On every residue, the decoder is the XOR of the two highest bits of the canonical representative
written in `max 2 w` bits (a leading zero is used at width one). For any finite set `S` of
indices and integer `B`, if `|e i| ≤ B` for every `i ∈ S`, then `|∑ i ∈ S, e i| ≤ |S| * B`,
including the empty set. The recovery guarantee is the power-of-two version of the deterministic
rounding step in Regev, §5, proof of Lemma 5.1, and Peikert, §5.2.1, following Eq. (5.2.2). -/
theorem half_modulus_bit_decoding {ι : Type*} {w : ℕ} (hw : 1 ≤ w) :
    (∀ x : ZMod (2 ^ w), (coefficientCompression (2 ^ w) 1).1 x =
      if 2 ^ w ≤ 4 * x.val ∧ 4 * x.val < 3 * 2 ^ w then (1 : ZMod 2) else 0) ∧
    (∀ (b : Bool) (e : ℤ), 4 * |e| < (2 ^ w : ℤ) →
      (coefficientCompression (2 ^ w) 1).1
        (((b.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) + (e : ZMod (2 ^ w))) =
        (b.toNat : ZMod 2)) ∧
    (∀ x : ZMod (2 ^ w), (coefficientCompression (2 ^ w) 1).1 x =
      ((x.val.testBit (max 2 w - 1) ^^ x.val.testBit (max 2 w - 2)).toNat : ZMod 2)) ∧
    (∀ (S : Finset ι) (e : ι → ℤ) (B : ℤ), (∀ i ∈ S, |e i| ≤ B) →
      |∑ i ∈ S, e i| ≤ (S.card : ℤ) * B) := by
  refine ⟨compress_bit_eq_ite, ?_, compress_bit_eq_xor hw, ?_⟩
  · intro b e he
    have hhalf : 2 * 2 ^ (w - 1) = (2 : ℕ) ^ w := by
      calc
        _ = 2 ^ (w - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
        _ = 2 ^ w := by rw [Nat.sub_add_cancel hw]
    exact compress_bit_add_error hhalf b e (by exact_mod_cast he)
  · intro S e B he
    calc
      |∑ i ∈ S, e i| ≤ ∑ i ∈ S, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum he
      _ = (S.card : ℤ) * B := by simp [Finset.sum_const]

end Cslib.Crypto.PublicKey.Lattice
