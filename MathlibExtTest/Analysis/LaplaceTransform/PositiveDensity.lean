/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.PositiveDensity

/-! # Positive-density Laplace integral tests -/

@[expose] public section

open MeasureTheory Real Set

-- For the unit density the transform at frequency one is one, and no other frequency has it.
example {r : ℝ} (hr : ∫ t in Ioi (0 : ℝ), exp (-r * t) = 1) : r = 1 := by
  apply eq_of_laplaceIntegral_eq_of_ne_zero (f := fun _ => 1) (fun _ _ => one_pos) one_ne_zero
  · simpa only [mul_one] using hr
  · simpa using integral_exp_neg_Ioi_zero
