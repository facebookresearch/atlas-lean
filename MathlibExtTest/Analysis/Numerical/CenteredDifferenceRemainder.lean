/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.Numerical.CenteredDifferenceRemainder

namespace MetaMathlibExt

private theorem cubic_smooth : ContDiff ℝ 3 (fun t : ℝ ↦ t ^ 3) := contDiff_id.pow 3

private theorem cubic_deriv (t : ℝ) : deriv (fun y : ℝ ↦ y ^ 3) t = 3 * t ^ 2 := by
  simp

private theorem cubic_unit_quotient : (((0 : ℝ) + 1) ^ 3 - (0 - 1) ^ 3) / (2 * 1) = 1 := by
  norm_num

private theorem cubic_third_deriv (t : ℝ) : iteratedDeriv 3 (fun y : ℝ ↦ y ^ 3) t = 6 := by
  have h₂ : deriv (fun y : ℝ ↦ 3 * y ^ 2) = fun y ↦ 6 * y := by
    funext y
    rw [deriv_const_mul_field, (hasDerivAt_pow 2 y).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, funext cubic_deriv, h₂,
    deriv_const_mul_id]

-- At the origin with unit step, the quotient is 1 but the derivative is 0.
-- The signed cubic remainder must therefore be subtracted, with coefficient exactly 1/6.
example : ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, (0 : ℝ) = 1 - 1 / 6 * iteratedDeriv 3 (fun t ↦ t ^ 3) ξ := by
  have hd : deriv (fun t : ℝ ↦ t ^ 3) 0 = 0 := by norm_num [cubic_deriv]
  obtain ⟨ξ, hξ, h⟩ := exists_deriv_eq_centered_difference_sub_remainder
    (f := fun t ↦ t ^ 3) (x := 0) (h := 1) (by norm_num) cubic_smooth.contDiffOn
  refine ⟨ξ, by simpa using hξ, ?_⟩
  change deriv (fun t : ℝ ↦ t ^ 3) 0 =
    (((0 : ℝ) + 1) ^ 3 - (0 - 1) ^ 3) / (2 * 1) -
      (1 : ℝ) ^ 2 / 6 * iteratedDeriv 3 (fun t ↦ t ^ 3) ξ at h
  rw [hd, cubic_unit_quotient, one_pow] at h
  exact h

-- Apply the error bound with the sharp bound `6` on the third derivative.
example : |(1 : ℝ) - deriv (fun t : ℝ ↦ t ^ 3) 0| ≤ 1 := by
  calc
    |(1 : ℝ) - deriv (fun t : ℝ ↦ t ^ 3) 0| =
        |(((0 : ℝ) + 1) ^ 3 - (0 - 1) ^ 3) / (2 * 1) - deriv (fun t : ℝ ↦ t ^ 3) 0| := by
          rw [cubic_unit_quotient]
    _ ≤ (1 : ℝ) ^ 2 / 6 * 6 :=
      abs_centered_difference_sub_deriv_le (by norm_num) cubic_smooth.contDiffOn
        (fun t _ ↦ by rw [cubic_third_deriv]; norm_num)
    _ = 1 := by norm_num

-- Evaluate the two sides independently: the error actually attains the bound.
example :
    |(((0 : ℝ) + 1) ^ 3 - (0 - 1) ^ 3) / (2 * 1) - deriv (fun t : ℝ ↦ t ^ 3) 0| =
      (1 : ℝ) ^ 2 / 6 * 6 := by
  rw [cubic_unit_quotient]
  norm_num [cubic_deriv]

private theorem quartic_deriv (t : ℝ) : deriv (fun y : ℝ ↦ y ^ 4) t = 4 * t ^ 3 := by
  simp

private theorem quartic_third_deriv (t : ℝ) : iteratedDeriv 3 (fun y : ℝ ↦ y ^ 4) t = 24 * t := by
  have h₂ : deriv (fun y : ℝ ↦ 4 * y ^ 3) = fun y ↦ 12 * y ^ 2 := by
    funext y
    rw [deriv_const_mul_field, (hasDerivAt_pow 3 y).deriv]
    ring
  have h₃ : deriv (fun y : ℝ ↦ 12 * y ^ 2) = fun y ↦ 24 * y := by
    funext y
    rw [deriv_const_mul_field, (hasDerivAt_pow 2 y).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, funext quartic_deriv, h₂, h₃]

-- At `x = 1` and `h = 2`, the quotient is 20 and the derivative is 4.
-- The third derivative varies with the witness, so the exact remainder forces `ξ = 1`.
example : ∃ ξ ∈ Set.Ioo (-1 : ℝ) 3, ξ = 1 ∧
    (4 : ℝ) = 20 - (2 : ℝ) ^ 2 / 6 * iteratedDeriv 3 (fun t : ℝ ↦ t ^ 4) ξ := by
  have hs : ContDiff ℝ 3 (fun t : ℝ ↦ t ^ 4) := contDiff_id.pow 4
  have hd : deriv (fun t : ℝ ↦ t ^ 4) 1 = 4 := by norm_num [quartic_deriv]
  have hq : (((1 : ℝ) + 2) ^ 4 - (1 - 2) ^ 4) / (2 * 2) = 20 := by norm_num
  obtain ⟨ξ, hξ, h⟩ := exists_deriv_eq_centered_difference_sub_remainder
    (f := fun t ↦ t ^ 4) (x := 1) (h := 2) (by norm_num) hs.contDiffOn
  change deriv (fun t : ℝ ↦ t ^ 4) 1 =
    (((1 : ℝ) + 2) ^ 4 - (1 - 2) ^ 4) / (2 * 2) -
      (2 : ℝ) ^ 2 / 6 * iteratedDeriv 3 (fun t : ℝ ↦ t ^ 4) ξ at h
  rw [hd, hq] at h
  have hξone : ξ = 1 := by
    rw [quartic_third_deriv] at h
    norm_num at h
    linarith
  refine ⟨ξ, ?_, hξone, h⟩
  convert hξ using 1
  norm_num

end MetaMathlibExt
