/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.NoncentralChiSquareMatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for non-central chi-square matching

Littlewood's inequality with $(a, b, c) = (2, 3, 4)$ is strict for the weights $(1, 2)$, through
its equality case, and an equality for the weights $(1, 1, 0)$, whose nonzero weights are equal
although not all weights are. The matching equations with $u = 1$ and $v = 3/4$ have the solution
$d = -4$, $\delta = 4$, with negative $d$, as `exists_ltz_solution_iff` allows; for the weights
$(1, 2)$ they have no solution with $\delta > 0$.
-/

namespace MathlibExtTest.Probability.Distributions.NoncentralChiSquareMatching

open MathlibExt.Probability.Distributions.NoncentralChiSquareMatching

/-- Littlewood's inequality is strict for the weights `(1, 2)`: they are nonzero and unequal. -/
example :
    (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ (3 : ℝ)) ^ ((4 : ℝ) - 2) <
      (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ (2 : ℝ)) ^ ((4 : ℝ) - 3) *
        (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ (4 : ℝ)) ^ ((3 : ℝ) - 2) := by
  have h := littlewood_sum_rpow Finset.univ (lam := ![1, 2])
    (by intro i _; fin_cases i <;> norm_num) (a := 2) (b := 3) (c := 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_le_of_ne h.1 fun heq => ?_
  have h01 := h.2.1 heq 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by norm_num) (by norm_num)
  norm_num at h01

/-- Littlewood's inequality is an equality for the weights `(1, 1, 0)`: the equality case asks
only the nonzero weights to be equal. -/
example :
    (∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i ^ (3 : ℝ)) ^ ((4 : ℝ) - 2) =
      (∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i ^ (2 : ℝ)) ^ ((4 : ℝ) - 3) *
        (∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i ^ (4 : ℝ)) ^ ((3 : ℝ) - 2) := by
  have h := littlewood_sum_rpow Finset.univ (lam := ![1, 1, 0])
    (by intro i _; fin_cases i <;> norm_num) (a := 2) (b := 3) (c := 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine h.2.2 fun i _ j _ hi hj => ?_
  fin_cases i <;> fin_cases j <;> simp_all

/-- `4 ^ (3 / 2) = 8`. -/
private theorem four_rpow_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- For `u = 1` and `v = 3/4`, the matching equations hold at `d = -4`, `δ = 4`: a solution
with `δ > 0` whose `d` is negative. -/
example : (0 : ℝ) < -4 + 2 * 4 ∧ (0 : ℝ) < 4 ∧
    ((-4 : ℝ) + 3 * 4) / (-4 + 2 * 4) ^ ((3 : ℝ) / 2) = 1 ∧
    ((-4 : ℝ) + 4 * 4) / (-4 + 2 * 4) ^ 2 = 3 / 4 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  rw [show (-4 : ℝ) + 2 * 4 = 4 by norm_num, four_rpow_three_halves]
  norm_num

/-- The same instance through `exists_ltz_solution_iff`: since `3/4 < 1 ^ 2`, a solution
exists. -/
example : ∃ d δ : ℝ, 0 < d + 2 * δ ∧ 0 < δ ∧
    (d + 3 * δ) / (d + 2 * δ) ^ ((3 : ℝ) / 2) = 1 ∧ (d + 4 * δ) / (d + 2 * δ) ^ 2 = 3 / 4 :=
  (exists_ltz_solution_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- For the weights `(1, 2)` the matching equations have no solution with `δ > 0`. -/
example : ¬ ∃ d δ : ℝ, 0 < d + 2 * δ ∧ 0 < δ ∧
    (d + 3 * δ) / (d + 2 * δ) ^ ((3 : ℝ) / 2) =
      (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ 3) /
        (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ 2) ^ ((3 : ℝ) / 2) ∧
    (d + 4 * δ) / (d + 2 * δ) ^ 2 =
      (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ 4) /
        (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i ^ 2) ^ 2 :=
  not_exists_ltz_solution_of_weights Finset.univ (by intro i _; fin_cases i <;> norm_num)
    ⟨0, Finset.mem_univ _, by norm_num⟩

end MathlibExtTest.Probability.Distributions.NoncentralChiSquareMatching
