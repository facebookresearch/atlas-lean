/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

/-! # Checks for triangular value laws -/

open MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- `TRI(3, r = 1)`, with top atom `q = 1/4`. -/
private noncomputable def tri31 : TriParam := ⟨3, 1, by norm_num, by norm_num⟩

example : IsRegular (triLaw tri31) := isRegular_triLaw _

-- Below the atom quantile the curve is `v q`; above it the curve is `r (1 - q)`.
example : revenueCurve (triLaw tri31) (1 / 2) = 1 / 2 := by
  rw [revenueCurve_triLaw tri31 (by norm_num) (by norm_num)]
  simp [tri31]; norm_num

example : revenueCurve (triLaw tri31) (1 / 8) = 3 / 8 := by
  rw [revenueCurve_triLaw tri31 (by norm_num) (by norm_num)]
  simp [tri31]; norm_num

-- The top value sells with probability `r / (v + r)`; above it nothing sells.
example : acceptProb (triLaw tri31) 3 = 1 / 4 := by
  rw [acceptProb_triLaw]; simp [tri31]; norm_num

example : acceptProb (triLaw tri31) 4 = 0 := by
  rw [acceptProb_triLaw]; simp [tri31]; norm_num
