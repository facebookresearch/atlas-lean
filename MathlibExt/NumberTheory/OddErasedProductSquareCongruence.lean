/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Squared erased products of the odd residues

For $e \ge 1$, summing the squared products of the positive odd numbers below $2^e$ with
one factor omitted in turn gives $2^{e-1}$ modulo $2^e$. Inversion permutes the odd residues,
so the sum is the square of the full odd product times the sum of the odd squares. Pairing the
terms in the lower and upper halves gives the latter sum by induction.

## References

* Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
  Sequences 29 (2026), Article 26.3.1, pp. 1–10, Proposition 22 and the square-residue pairing
  in Lemma 20 (§3), https://cs.uwaterloo.ca/journals/JIS/VOL29/Davis/davis9.pdf.
-/

namespace MetaMathlibExt

open Finset
open scoped BigOperators

private theorem sum_indexed_odd_squares (k : ℕ) :
    (∑ i ∈ range (2 ^ k), (2 * (i : ℤ) + 1) ^ 2) ≡ (2 : ℤ) ^ k [ZMOD 2 ^ (k + 1)] := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let n : ℕ := 2 ^ k
    have hn : (2 : ℤ) ^ k = n := by simp [n]
    have hsplit : 2 ^ (k + 1) = n + n := by simp [n, pow_succ, mul_two]
    have hdouble : (2 : ℤ) ^ (k + 1) = 2 * n := by rw [pow_succ, hn, mul_comm]
    have hmod : (2 : ℤ) ^ (k + 1 + 1) = 2 * (2 * n) := by rw [pow_succ, hdouble, mul_comm]
    rw [hsplit, sum_range_add, hmod, hdouble]
    have hpair : (∑ i ∈ range n, (2 * ((n + i : ℕ) : ℤ) + 1) ^ 2) ≡
        (∑ i ∈ range n, (2 * (i : ℤ) + 1) ^ 2) [ZMOD 2 * (2 * n)] := by
      apply Int.ModEq.sum
      intro i _
      refine Int.modEq_iff_dvd.mpr ⟨-(2 * (i : ℤ) + 1 + n), ?_⟩
      push_cast
      ring
    refine ((Int.ModEq.refl _).add hpair).trans ?_
    rw [← two_mul, ← hdouble]
    simpa only [n, pow_succ' (2 : ℤ) k] using ih.mul_left' (c := 2)

private theorem odd_squares_modEq (k : ℕ) :
    (∑ i ∈ oddBelowTwoPow (k + 1), (i : ℤ) ^ 2) ≡ (2 : ℤ) ^ k [ZMOD 2 ^ (k + 1)] := by
  have hsum : (∑ i ∈ range (2 ^ k), (2 * (i : ℤ) + 1) ^ 2) =
      ∑ i ∈ oddBelowTwoPow (k + 1), (i : ℤ) ^ 2 := by
    refine sum_nbij' (fun i ↦ 2 * i + 1) (fun j ↦ j / 2) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_range, mem_oddSet, Nat.odd_iff, pow_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, implies_true] <;> omega
  rw [← hsum]
  exact sum_indexed_odd_squares k

/--
**Squared products of the odd residues omitting one factor.** Let $e \ge 1$ and let
$S_e$ be the set of odd positive integers below $2^e$. Then, as integers,
$$\sum_{i \in S_e} \Bigl(\prod_{j \in S_e \setminus \{i\}} j\Bigr)^2 \equiv 2^{e-1} \pmod{2^e}.$$

Each squared product equals the paper's $((2^e-1)!!)^2/i^2$; the product form avoids an exact
division for every summand.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Proposition 22.
-/
public theorem sum_square_erased_oddSet_product_congr
    (e : ℕ) (he : 1 ≤ e) :
    (2 : ℤ) ^ e ∣
      (∑ i ∈ oddBelowTwoPow e, (∏ j ∈ (oddBelowTwoPow e).erase i, (j : ℤ)) ^ 2) -
        (2 : ℤ) ^ (e - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  let R := ZMod (2 ^ (k + 1))
  let s := oddBelowTwoPow (k + 1)
  let P : R := ∏ j ∈ s, (j : R)
  let : NeZero (2 ^ (k + 1) : ℕ) := ⟨by positivity⟩
  have hunit {i : ℕ} (hi : i ∈ s) : IsUnit (i : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k)).2
      ((mem_oddSet _ _).mp hi).2.2.not_two_dvd_nat
  -- The least nonnegative representative of the inverse is another index of the sum.
  let invIndex (i : ℕ) := ((i : R)⁻¹).val
  have hcast (i : ℕ) : (invIndex i : R) = (i : R)⁻¹ := ZMod.natCast_zmod_val _
  have hmem (i : ℕ) (hi : i ∈ s) : invIndex i ∈ s := by
    have hu : IsUnit (invIndex i : R) := by
      rw [hcast]
      obtain ⟨u, hu⟩ := hunit hi
      rw [← hu, ZMod.inv_coe_unit]
      exact (u⁻¹).isUnit
    have hodd := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k)).mp hu
    have hodd' : Odd (invIndex i) := Nat.not_even_iff_odd.mp fun h ↦ hodd h.two_dvd
    refine (mem_oddSet _ _).mpr ⟨?_, ZMod.val_lt _, hodd'⟩
    have := hodd'.pos
    omega
  have hinvol (i : ℕ) (hi : i ∈ s) : invIndex (invIndex i) = i := by
    change ((invIndex i : R)⁻¹).val = i
    rw [hcast, ZMod.inv_eq_of_mul_eq_one _ _ _ (ZMod.inv_mul_of_unit _ (hunit hi))]
    exact ZMod.val_natCast_of_lt ((mem_oddSet _ _).mp hi).2.1
  have hperm : (∑ i ∈ s, ((i : R)⁻¹) ^ 2) = ∑ i ∈ s, (i : R) ^ 2 := by
    refine sum_nbij' invIndex invIndex hmem hmem hinvol hinvol fun i _ ↦ ?_
    rw [hcast]
  have herase : (∑ i ∈ s, (∏ j ∈ s.erase i, (j : R)) ^ 2) =
      P ^ 2 * (∑ i ∈ s, ((i : R)⁻¹) ^ 2) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← mul_pow]
    congr 1
    dsimp [P]
    rw [← prod_erase_mul s (fun j ↦ (j : R)) hi, mul_assoc, ZMod.mul_inv_of_unit _ (hunit hi),
      mul_one]
  have hsq : (∑ i ∈ s, (i : R) ^ 2) = (2 : R) ^ k := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (k + 1))).mpr
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using odd_squares_modEq k)
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using h
  have hodd : Odd (∏ i ∈ s, (i : ℤ)) := by
    refine Finset.prod_induction (fun i : ℕ ↦ (i : ℤ)) Odd
      (fun _ _ ha hb ↦ ha.mul hb) (by decide) ?_
    intro i hi
    obtain ⟨q, hq⟩ := ((mem_oddSet _ _).mp hi).2.2
    exact ⟨q, by exact_mod_cast hq⟩
  obtain ⟨q, hq⟩ := hodd
  have hP : P = 2 * (q : R) + 1 := by
    simpa only [P, Int.cast_prod, Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one] using congrArg (Int.cast (R := R)) hq
  have hz : (2 : R) * (2 : R) ^ k = 0 := by
    rw [← pow_succ', ← Nat.cast_ofNat (R := R), ← Nat.cast_pow]
    exact ZMod.natCast_self _
  have habsorb : P ^ 2 * (2 : R) ^ k = (2 : R) ^ k := by
    rw [hP]
    linear_combination (2 * (q : R) ^ 2 + 2 * (q : R)) * hz
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [← Nat.cast_ofNat (R := ℤ), ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((_ : ℤ) : R) = 0
  push_cast
  change (∑ i ∈ s, (∏ j ∈ s.erase i, (j : R)) ^ 2) - (2 : R) ^ k = 0
  rw [herase, hperm, hsq, habsorb, sub_self]

end MetaMathlibExt
