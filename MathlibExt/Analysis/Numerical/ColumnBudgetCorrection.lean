/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Matrix corrections preserving column sums

Adding a matrix with zero column sums preserves the sum of each column of a given
matrix. For a fixed input, independently bounding the sum of absolute changes in each
column gives one budget for the output change. To hit intervals, balance the mandatory
positive and negative parts of that change before constructing the correction.
-/

public section

namespace MathlibExt.Analysis.Numerical

open Matrix Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- For a fixed real input `x` and nonnegative column budgets `c`, an output change `z`
can be realized by a real matrix `E` with zero column sums and sum of absolute entries in
each column `j` at most `c j` if and only if `z` sums to zero and the sum of the absolute
values of its entries is at most `∑ j, c j * |x j|`. The row and column types are finite
but need not have the same size. -/
theorem column_correction_output_iff (x c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (z : I → ℝ) :
    (∃ E : Matrix I J ℝ, (∀ j, (∑ i, E i j) = 0 ∧ (∑ i, |E i j|) ≤ c j) ∧ E *ᵥ x = z) ↔
    (∑ i, z i) = 0 ∧ (∑ i, |z i|) ≤ ∑ j, c j * |x j| := by
  constructor
  · rintro ⟨E, h, rfl⟩
    simp only [mulVec_apply, dotProduct, row_apply]
    constructor
    · rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul, (h j).1, zero_mul]
    · calc
        _ ≤ ∑ i, ∑ j, |E i j * x j| := sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
        _ = ∑ j, (∑ i, |E i j|) * |x j| := by
          rw [sum_comm]
          simp only [sum_mul, abs_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).2 (abs_nonneg _)
  · rintro ⟨hz, hbudget⟩
    let C := ∑ j, c j * |x j|
    have hC : 0 ≤ C := sum_nonneg fun j _ => mul_nonneg (hc j) (abs_nonneg _)
    let v (j : J) := if 0 ≤ x j then c j else -c j
    have hv (j : J) : |v j| = c j := by
      unfold v
      split <;> simp [abs_of_nonneg (hc j)]
    have dot : (∑ j, v j * x j) = C := by
      apply sum_congr rfl
      intro j _
      unfold v
      split
      · next h => rw [abs_of_nonneg h]
      · next h => rw [abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]
    let u (i : I) := z i / C
    have mass : (∑ i, u i) = 0 := by simp only [u, div_eq_mul_inv, ← sum_mul, hz, zero_mul]
    have size : (∑ i, |u i|) ≤ 1 := by
      simp only [u, abs_div, abs_of_nonneg hC]
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv]
      rcases hC.eq_or_lt with h | h
      · simp [← h]
      apply (div_le_iff₀ h).mpr
      rw [one_mul]
      exact hbudget
    refine ⟨vecMulVec u v, ?_, ?_⟩
    · intro j
      simp only [vecMulVec_apply, abs_mul, ← sum_mul, mass, zero_mul, hv, true_and]
      exact mul_le_of_le_one_left (hc j) size
    · funext i
      change (∑ j, u i * v j * x j) = z i
      simp only [mul_assoc, ← mul_sum, dot, u]
      rcases hC.eq_or_lt with h | h
      · have hi : |z i| ≤ C :=
          (single_le_sum (f := fun k => |z k|) (fun k _ => abs_nonneg _) (mem_univ i)).trans hbudget
        have hzero : z i = 0 := abs_nonpos_iff.mp (hi.trans_eq h.symm)
        simp [hzero]
      exact div_mul_cancel₀ _ h.ne'

/-- Suppose `L i ≤ U i` are real target intervals for the output change at a fixed input
`x`. A matrix with zero column sums and sum of absolute entries in each column `j` at
most `c j ≥ 0` hits all the intervals exactly when the sums of the endpoints bracket zero
and the output budget covers twice the larger of the forced positive and negative masses. -/
theorem exists_column_correction_iff (x c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (L U : I → ℝ) (hLU : ∀ i, L i ≤ U i) :
    (∃ E : Matrix I J ℝ, (∀ j, (∑ i, E i j) = 0 ∧ (∑ i, |E i j|) ≤ c j) ∧
      ∀ i, L i ≤ (E *ᵥ x) i ∧ (E *ᵥ x) i ≤ U i) ↔
    (∑ i, L i) ≤ 0 ∧ 0 ≤ (∑ i, U i) ∧
      2 * max (∑ i, max 0 (L i)) (∑ i, max 0 (-U i)) ≤ ∑ j, c j * |x j| := by
  constructor
  · rintro ⟨E, hE, h⟩
    let z := E *ᵥ x
    obtain ⟨hz, hb⟩ := (column_correction_output_iff x c hc z).mp ⟨E, hE, rfl⟩
    refine ⟨(sum_le_sum fun i _ => (h i).1).trans_eq hz,
      hz.ge.trans (sum_le_sum fun i _ => (h i).2), le_trans ?_ hb⟩
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply max_le
    · calc
        _ ≤ ∑ i, (|z i| + z i) := by
          rw [mul_sum]
          apply sum_le_sum
          intro i _
          have hi : L i ≤ z i := (h i).1
          rcases le_total 0 (L i) with h₁ | h₁
          · rw [max_eq_right h₁]; linarith [le_abs_self (z i)]
          · rw [max_eq_left h₁]; linarith [neg_le_abs (z i)]
        _ = _ := by rw [sum_add_distrib, hz, add_zero]
    · calc
        _ ≤ ∑ i, (|z i| - z i) := by
          rw [mul_sum]
          apply sum_le_sum
          intro i _
          have hi : z i ≤ U i := (h i).2
          rcases le_total 0 (-U i) with h₁ | h₁
          · rw [max_eq_right h₁]; linarith [neg_le_abs (z i)]
          · rw [max_eq_left h₁]; linarith [le_abs_self (z i)]
        _ = _ := by rw [sum_sub_distrib, hz, sub_zero]
  · rintro ⟨hL, hU, hb⟩
    have fill (a b : I → ℝ) (t : ℝ) (hab : ∀ i, a i ≤ b i)
        (ha : (∑ i, a i) ≤ t) (ht : t ≤ ∑ i, b i) :
        ∃ p : I → ℝ, (∀ i, a i ≤ p i ∧ p i ≤ b i) ∧ (∑ i, p i) = t := by
      let D := (∑ i, b i) - ∑ i, a i
      rcases ha.eq_or_lt with he | he
      · exact ⟨a, fun i => ⟨le_rfl, hab i⟩, he⟩
      have hd : 0 < D := sub_pos.mpr (he.trans_le ht)
      let r := (t - ∑ i, a i) / D
      have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha) hd.le
      have hr' : r ≤ 1 := by
        apply (div_le_iff₀ hd).mpr
        rw [one_mul]
        exact sub_le_sub_right ht _
      refine ⟨fun i => a i + r * (b i - a i), fun i => ?_, ?_⟩
      · have hi := sub_nonneg.mpr (hab i)
        exact ⟨le_add_of_nonneg_right (mul_nonneg hr hi), by
          linarith [mul_le_of_le_one_left hi hr']⟩
      · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
        change (∑ i, a i) + r * D = t
        rw [show r * D = t - ∑ i, a i from div_mul_cancel₀ _ hd.ne']
        exact add_sub_cancel _ _
    let T := max (∑ i, max 0 (L i)) (∑ i, max 0 (-U i))
    have split (a : ℝ) : max 0 a - max 0 (-a) = a := by
      rcases le_total 0 a with ha | ha
      · rw [max_eq_right ha, max_eq_left (neg_nonpos.mpr ha), sub_zero]
      · rw [max_eq_left ha, max_eq_right (neg_nonneg.mpr ha), sub_neg_eq_add, zero_add]
    have parts (a : I → ℝ) : (∑ i, max 0 (a i)) - (∑ i, max 0 (-a i)) = ∑ i, a i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => split (a i)
    have hp (i : I) := max_le_max (le_refl (0 : ℝ)) (hLU i)
    have hn (i : I) := max_le_max (le_refl (0 : ℝ)) (neg_le_neg (hLU i))
    obtain ⟨p, hp', sp⟩ := fill _ _ T hp (le_max_left _ _) (max_le
      (sum_le_sum fun i _ => hp i) (by linarith [parts U]))
    obtain ⟨n, hn', sn⟩ := fill _ _ T hn (le_max_right _ _) (max_le
      (by linarith [parts L]) (sum_le_sum fun i _ => hn i))
    let z (i : I) := p i - n i
    have hz : (∑ i, z i) = 0 := by simp only [z, sum_sub_distrib, sp, sn, sub_self]
    have cost : (∑ i, |z i|) ≤ 2 * T := by
      calc
        _ ≤ ∑ i, (p i + n i) := by
          apply sum_le_sum
          intro i _
          have hp0 := (le_max_left _ _).trans (hp' i).1
          have hn0 := (le_max_left _ _).trans (hn' i).1
          unfold z
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = _ := by rw [sum_add_distrib, sp, sn, two_mul]
    obtain ⟨E, hE, hout⟩ := (column_correction_output_iff x c hc z).mpr ⟨hz, cost.trans hb⟩
    refine ⟨E, hE, fun i => ?_⟩
    rw [hout]
    exact ⟨(split (L i)).symm.le.trans (sub_le_sub (hp' i).1 (hn' i).2),
      (sub_le_sub (hp' i).2 (hn' i).1).trans_eq (split (U i))⟩

end MathlibExt.Analysis.Numerical
