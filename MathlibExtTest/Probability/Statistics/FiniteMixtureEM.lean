/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.FiniteMixtureEM
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for EM with nonnegative component weights

Direct evaluations of `responsibility` and `proportions` on a weight matrix whose rows and
columns have different sums, so that normalizing by the wrong index changes the value, with the
zero-row and zero-sum conventions; then instances of Gibbs' inequality and of EM ascent.
-/

@[expose] public section

open Finset ProbabilityTheory.FiniteMixtureEM MathlibExt.Probability.FiniteDist

namespace MathlibExtTest.Probability.Statistics.FiniteMixtureEM

/-- Test weights: row `0` is `(1, 3, 0)` with sum `4`, row `1` is zero, and column `1` sums to `3`
while column `0` sums to `1`. -/
noncomputable def w : Fin 2 → Fin 3 → ℝ := ![![1, 3, 0], ![0, 0, 0]]

example : responsibility w 0 1 = 3 / 4 := by
  simp [responsibility, w, Fin.sum_univ_three]
  norm_num

example : responsibility w 0 0 = 1 / 4 := by
  simp [responsibility, w, Fin.sum_univ_three]
  norm_num

example : responsibility w 0 2 = 0 := by
  simp [responsibility, w]

/-- The zero row has responsibility `0` everywhere (`x / 0 = 0`). -/
example : responsibility w 1 0 = 0 := by
  simp [responsibility, w]

/-- Normalizing by the row, not by the column (`3 / 3 = 1`), nor taking the raw weight. -/
example : responsibility w 0 1 ≠ 1 ∧ responsibility w 0 1 ≠ 3 := by
  simp only [responsibility, w, Fin.sum_univ_three]
  norm_num

example : proportions ![1, 2, 5] = ![1 / 8, 1 / 4, 5 / 8] := by
  funext j
  fin_cases j <;> simp [proportions, Fin.sum_univ_three] <;> norm_num

/-- Normalization divides by the total `8`, not by the largest entry `5`. -/
example : proportions ![1, 2, 5] 2 ≠ 1 := by
  simp only [proportions, Fin.sum_univ_three]
  norm_num

/-- The zero vector has zero proportions (`x / 0 = 0`), so it is not a probability vector. -/
example : proportions (0 : Fin 3 → ℝ) = 0 ∧ ¬ IsDist (proportions (0 : Fin 3 → ℝ)) := by
  refine ⟨by funext j; simp [proportions], fun h => ?_⟩
  have h1 := h.2
  simp [proportions] at h1

example : IsDist (proportions ![1, 2, 5]) :=
  isDist_proportions (fun j => by fin_cases j <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)

/-- Gibbs' inequality at the uniform vector against `A = (1, 2, 5)`. -/
example : ∏ j, (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j ^ (![1, 2, 5] : Fin 3 → ℝ) j
    ≤ ∏ j, proportions ![1, 2, 5] j ^ (![1, 2, 5] : Fin 3 → ℝ) j :=
  prod_rpow_le_prod_proportions_rpow (fun j => by fin_cases j <;> norm_num)
    ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩

/-- The responsibility-weighted geometric product of `w` is positive although `w` has zeros. -/
example : 0 < ∏ i, ∏ j, w i j ^ responsibility w i j :=
  prod_prod_rpow_responsibility_pos fun i j => by fin_cases i <;> fin_cases j <;> simp [w]

/-- EM ascent with no penalty: replacing `w` by itself satisfies the surrogate hypothesis. -/
example : (∏ i, ∑ j, w i j) * 1 ≤ (∏ i, ∑ j, w i j) * 1 :=
  prod_sum_mul_le_of_surrogate_le (w := w) (w' := w)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [w])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [w]) zero_le_one le_rfl

end MathlibExtTest.Probability.Statistics.FiniteMixtureEM
