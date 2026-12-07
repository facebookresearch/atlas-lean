/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open MetaMathlibExt

private theorem lucasU_three (k : ℕ) :
    lucasU (kJacobsthalParams k) 3 = (k : ℤ) ^ 2 + 2 := by
  obtain ⟨hp, hq⟩ := kJacobsthalParams_p_q k
  rw [lucasU_add_two (kJacobsthalParams k) 1, hp, hq,
    lucasU_kJacobsthalParams_two, lucasU_one]
  ring

-- At k = n = 1 the integrands are 1 and 6 + 6x, respectively.
example : (lucasU (kJacobsthalParams 1) 2 : ℝ) = 1 ∧
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ (0 : ℤ)) = 1 := by
  constructor
  · norm_num [lucasU_kJacobsthalParams_two]
  · norm_num [intervalIntegral.integral_const]

example : (lucasU (kJacobsthalParams 1) 3 : ℝ) = 3 ∧
    (1 / 4 : ℝ) * (∫ x in (-1 : ℝ)..1, (6 + 6 * x) * (5 + 3 * x) ^ (0 : ℤ)) = 3 := by
  constructor
  · norm_num [lucasU_three]
  · simp only [zpow_zero, mul_one]
    have hc : Continuous (fun _ : ℝ => (6 : ℝ)) := continuous_const
    have hl : Continuous (fun x : ℝ => 6 * x) := continuous_const.mul continuous_id
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num

-- At k = 0 and n = 1 the even prefactor vanishes and the odd kernel is constant.
example : (lucasU (kJacobsthalParams 0) 2 : ℝ) = 0 ∧
    (0 / 2 : ℝ) * (∫ _ in (-1 : ℝ)..1, (4 : ℝ) ^ (0 : ℤ)) = 0 := by
  norm_num [lucasU_kJacobsthalParams_two]

example : (lucasU (kJacobsthalParams 0) 3 : ℝ) = 2 ∧
    (1 / 4 : ℝ) * (∫ _ in (-1 : ℝ)..1, (4 : ℝ)) = 2 := by
  constructor
  · norm_num [lucasU_three]
  · norm_num [intervalIntegral.integral_const]

-- At n = 0 the even prefactor vanishes, and the odd reciprocal cancels on the whole interval.
example : (lucasU (kJacobsthalParams 1) 0 : ℝ) = 0 ∧
    (0 : ℝ) * (∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ (-1 : ℤ)) = 0 := by
  norm_num [lucasU_zero]

example : (lucasU (kJacobsthalParams 1) 1 : ℝ) = 1 ∧
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (5 + 3 * x) * (5 + 3 * x) ^ (-1 : ℤ)) = 1 := by
  constructor
  · norm_num [lucasU_one]
  · have h : (∫ x in (-1 : ℝ)..1, (5 + 3 * x) * (5 + 3 * x) ^ (-1 : ℤ)) =
        ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne : 5 + 3 * x ≠ 0 := by linarith [hx.1]
      simp only [zpow_neg_one, mul_inv_cancel₀ hne]
    rw [h]
    norm_num [intervalIntegral.integral_const]

-- Client: the odd formula at k = n = 1 gives a linear integral.
example : (lucasU (kJacobsthalParams 1) 3 : ℝ) =
    (1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..1, 6 + 6 * x := by
  have h := (lucasU_kJacobsthal_even_odd_eq_integral 1 1).2
  norm_num at h ⊢
  linarith
