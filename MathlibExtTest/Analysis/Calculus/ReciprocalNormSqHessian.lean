/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.ReciprocalNormSqHessian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The second derivative of a nonlinear residual matters -/

open MathlibExt.Analysis.Calculus

-- At zero, the first residual derivative vanishes but the second one contributes.
example : secondDifferential (fun y : ℝ => 1 + ‖y ^ 2 + 1‖ ^ 2 / (1 : ℝ)) 0 1 1 = 4 := by
  let r : ℝ → ℝ := fun y => y ^ 2 + 1
  have hC : ContDiff ℝ 2 r := by dsimp [r]; fun_prop
  have hD (y : ℝ) : fderiv ℝ r y 1 = 2 * y := by
    change fderiv ℝ (fun z : ℝ => z ^ 2 + 1) y 1 = _
    rw [fderiv_add_const, fderiv_fun_pow 2 differentiableAt_fun_id, fderiv_fun_id]
    simp
  have hD₂ : secondDifferential r 0 1 1 = 2 := by
    rw [← fderiv_apply_fixed ((differentiable_fderiv_of_contDiff_two hC) 0),
      show (fun y => fderiv ℝ r y 1) = (fun y => 2 * y) from funext hD]
    have h : HasDerivAt (fun y : ℝ => 2 * y) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    rw [h.hasFDerivAt.fderiv]
    norm_num
  change secondDifferential (fun y : ℝ => 1 + ‖r y‖ ^ 2 / (1 : ℝ)) 0 1 1 = 4
  rw [secondDifferential_one_add_normSq_div hC, hD₂, hD]
  norm_num [r, RCLike.inner_apply]
