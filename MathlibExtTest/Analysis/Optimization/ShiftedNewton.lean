/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.ShiftedNewton

/-! # Regression tests for singular shifts and the length safeguard -/

open MathlibExt.Analysis.Optimization.ShiftedNewton

example : shiftedSolve (0 : ℝ →L[ℝ] ℝ) 2 (θ := 1 / 2) (by norm_num) (by norm_num) = (1, -2) :=
  shiftedSolve_zero _ _ _

-- This nonzero Hessian is singular at shift one and the candidate must be skipped.
example : ¬ ShiftWorks (-(ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) (1 / 2) 1 := by
  intro h
  have he : shifted (-(ContinuousLinearMap.id ℝ ℝ)) 1 0 =
      shifted (-(ContinuousLinearMap.id ℝ ℝ)) 1 1 := by simp
  have hz : (0 : ℝ) = 1 := h.1 he
  norm_num at hz

example : safeguardLength 2 (1 : ℝ) (-1 / 4) = -2 := by
  norm_num [safeguardLength, Real.norm_eq_abs, max_def, smul_eq_mul]
