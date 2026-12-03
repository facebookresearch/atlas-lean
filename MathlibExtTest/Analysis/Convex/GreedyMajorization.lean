/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.GreedyMajorization
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the greedy majorization bound

The square function on `[0, 1/2]`, for vectors of total `1`: the greedy vector is
`(1/2, 1/2)`, so `q = 2` and `r = 0`, and the bound is `2 * (1/2) ^ 2 = 1/2`. -/

namespace MathlibExtTest.Analysis.Convex.GreedyMajorization

/-- The square function is strictly convex on `[0, 1/2]`. -/
lemma strictConvexOn_sq_Icc : StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) fun y : ℝ => y ^ 2 :=
  (strictConvexOn_pow (le_refl 2)).subset Set.Icc_subset_Ici_self (convex_Icc 0 (1 / 2))

/-- Any three frequencies of at most `1/2` that sum to `1` have squares summing to at most
`1/2`. -/
example (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 (1 / 2)) (hsum : ∑ i, x i = 1) :
    ∑ i, x i ^ 2 ≤ 1 / 2 := by
  have h := strictConvexOn_sq_Icc.convexOn.sum_le_mul_add_of_sum_eq (q := 2) (r := 0)
    (s := Finset.univ) (x := x) (by norm_num) (fun i _ => hx i) (by norm_num)
    (by rw [hsum]; norm_num)
  norm_num [Fin.sum_univ_two] at h ⊢
  linarith

/-- `(1/2, 1/2, 0)` attains the bound `1/2`: its entries are `0`, `r = 0` or `M = 1/2`, and two
of them equal `1/2`. -/
example : ∑ i, ![(1 / 2 : ℝ), 1 / 2, 0] i ^ 2 = 1 / 2 := by
  have h := (strictConvexOn_sq_Icc.sum_eq_mul_add_iff_of_sum_eq (q := 2) (r := 0)
    (s := Finset.univ) (x := ![(1 / 2 : ℝ), 1 / 2, 0]) (by norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (by norm_num)
    (by simp [Fin.sum_univ_succ]; norm_num)).2
    ⟨fun i _ => by fin_cases i <;> norm_num,
      by rw [Finset.card_filter, Fin.sum_univ_three]; norm_num⟩
  norm_num at h
  exact h

/-- `(1/2, 3/10, 1/5)` does not attain it, as `3/10` is none of `0`, `r = 0` and `M = 1/2`: its
squares sum to `19/50`. -/
example : ∑ i, ![(1 / 2 : ℝ), 3 / 10, 1 / 5] i ^ 2 ≠ 1 / 2 := by
  intro hsq
  have h := (strictConvexOn_sq_Icc.sum_eq_mul_add_iff_of_sum_eq (q := 2) (r := 0)
    (s := Finset.univ) (x := ![(1 / 2 : ℝ), 3 / 10, 1 / 5]) (by norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (by norm_num)
    (by simp [Fin.sum_univ_succ]; norm_num)).1 (by rw [hsq]; norm_num)
  have := h.1 1 (Finset.mem_univ _)
  norm_num at this

/-- The bound allows `r = M`: writing the total `1` as `1 * (1/2) + 1/2`, with `q = 1` and
`r = 1/2`, gives the same bound `1/2` for two frequencies of at most `1/2`. -/
example (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 (1 / 2)) (hsum : ∑ i, x i = 1) :
    ∑ i, x i ^ 2 ≤ 1 / 2 := by
  have h := strictConvexOn_sq_Icc.convexOn.sum_le_mul_add_of_sum_eq (q := 1) (r := 1 / 2)
    (s := Finset.univ) (x := x) (by norm_num) (fun i _ => hx i) (by norm_num)
    (by rw [hsum]; norm_num)
  norm_num [Fin.sum_univ_two] at h ⊢
  linarith

/-- The hypothesis `f 0 = 0` is needed: for the convex constant `1`, four frequencies `1/4`
give the sum `4`, above `2 * f (1/2) + f 0 = 3`. -/
example : ¬ (∑ _i : Fin 4, (fun _ : ℝ => (1 : ℝ)) (1 / 4) ≤
    2 * (fun _ : ℝ => (1 : ℝ)) (1 / 2) + (fun _ : ℝ => (1 : ℝ)) 0) := by
  norm_num

/-- Convexity is needed: for the concave square root, four frequencies `1/4` give the sum `2`,
above `2 * √(1/2) + √0 < 2`. -/
example : ¬ (∑ _i : Fin 4, Real.sqrt (1 / 4) ≤ 2 * Real.sqrt (1 / 2) + Real.sqrt 0) := by
  have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have h2 : Real.sqrt (1 / 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h4,
    Real.sqrt_zero]
  linarith

end MathlibExtTest.Analysis.Convex.GreedyMajorization
