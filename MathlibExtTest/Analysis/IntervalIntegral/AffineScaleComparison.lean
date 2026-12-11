/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.IntervalIntegral.AffineScaleComparison

/-! # Checks for the comparison of reflected terminal intervals -/

@[expose] public section

-- At zero midpoint and nonconstant slope, the lower half does not have strictly greater mass.
example :
    let G := fun y : ℝ => Real.exp (-(∫ t in (0 : ℝ)..y, 1 - 2 * t))
    let F := fun z : ℝ => (∫ y in (0 : ℝ)..z, G y) / ∫ y in (0 : ℝ)..1, G y
    ¬ 1 - F (1 - 1 / 2) < F (1 / 2) := by
  exact mt (intervalIntegral.one_sub_scaleRatio_lt_iff_of_affine
    (g := fun t => 1 - 2 * t) (a := 1) (b := -1) (fun t _ => by ring)
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).mp (by norm_num)

-- A gradient changing sign in the interval can still favor the lower terminal mass.
example :
    let G := fun y : ℝ => Real.exp (-(∫ t in (0 : ℝ)..y, -1 + 4 * t))
    let F := fun z : ℝ => (∫ y in (0 : ℝ)..z, G y) / ∫ y in (0 : ℝ)..1, G y
    1 - F (1 - 1 / 4) < F (1 / 4) := by
  exact (intervalIntegral.one_sub_scaleRatio_lt_iff_of_affine
    (g := fun t => -1 + 4 * t) (a := -1) (b := 3) (fun t _ => by ring)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)).mpr (by norm_num)
