/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Analytic.ReciprocalQuadratic

open FormalMultilinearSeries

-- An increment of -1 is inside the expansion at 1: it reaches 0, where the function equals 1.
example : HasSum (fun n : ℕ ↦
    ((-1 : ℂ) ^ n * (1 - Complex.I)⁻¹ ^ (n + 1)).im * (-1 : ℝ) ^ n) 1 := by
  have h : |(-1 : ℝ)| < Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  simpa using Real.hasSum_inv_one_add_sq_at_center h

-- At center 1 the certified radius is at least sqrt 2, strictly larger than the origin radius.
example : ENNReal.ofReal (Real.sqrt 2) ≤
    (ofScalars ℝ fun n ↦ ((-1 : ℂ) ^ n * (1 - Complex.I)⁻¹ ^ (n + 1)).im).radius := by
  have h : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    norm_num [Complex.norm_def, Complex.normSq_apply]
  rw [← h, ofReal_norm, eNorm_eq_nnNorm]
  simpa only [Complex.ofReal_one] using (Real.hasFPowerSeriesOnBall_inv_one_add_sq 1).r_le

-- The explicit series furnished at the origin has radius exactly one, not merely at least one.
example : (ofScalars ℝ fun n ↦ ((-1 : ℂ) ^ n * Complex.I ^ (n + 1)).im).radius = 1 := by
  apply Real.radius_eq_one_of_hasFPowerSeriesAt_inv_one_add_sq
  simpa using (Real.hasFPowerSeriesOnBall_inv_one_add_sq 0).hasFPowerSeriesAt
