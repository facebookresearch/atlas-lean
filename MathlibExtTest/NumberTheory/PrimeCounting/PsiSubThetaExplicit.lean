/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.PsiSubThetaExplicit

/-- Check the exported type using the canonical real power operation explicitly. -/
example : ∀ {x : ℝ}, 0 ≤ x →
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.387 * Real.sqrt x + 26 * Real.rpow x (1 / 3) :=
  @Chebyshev.psi_sub_theta_le_sqrt_add_cbrt

example {x : ℝ} (hx : Real.exp 22 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.387 * Real.sqrt x + 26 * x ^ (1 / 3 : ℝ) :=
  Chebyshev.psi_sub_theta_le_sqrt_add_cbrt ((Real.exp_pos 22).le.trans hx)

example :
    Chebyshev.psi (Real.exp 22) - Chebyshev.theta (Real.exp 22) ≤
      1.387 * Real.sqrt (Real.exp 22) + 26 * (Real.exp 22) ^ (1 / 3 : ℝ) :=
  Chebyshev.psi_sub_theta_le_sqrt_add_cbrt (Real.exp_pos 22).le

-- The new endpoint lies strictly below the paper formalization's threshold.
example : ¬ Real.exp 22 ≤ (0 : ℝ) ∧
    Chebyshev.psi 0 - Chebyshev.theta 0 ≤ 1.387 * Real.sqrt 0 + 26 * (0 : ℝ) ^ (1 / 3 : ℝ) :=
  ⟨not_le_of_gt (Real.exp_pos 22), Chebyshev.psi_sub_theta_le_sqrt_add_cbrt le_rfl⟩

example {x : ℝ} (hx : Real.exp 22 ≤ x) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ 3 * Real.sqrt x := by
  have hxpos := (Real.exp_pos 22).trans_le hx
  have hexp : (17 : ℝ) ≤ Real.exp (22 * (1 / 6 : ℝ)) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
  have hroot : 17 ≤ x ^ (1 / 6 : ℝ) := calc
    _ ≤ (Real.exp 22) ^ (1 / 6 : ℝ) := by rwa [← Real.exp_mul]
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos 22).le hx (by norm_num)
  have hcompare : 17 * x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := calc
    _ ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hxpos.le _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
      norm_num
  rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
  linarith only [Chebyshev.psi_sub_theta_le_sqrt_add_cbrt hxpos.le, hcompare, Real.sqrt_nonneg x]
