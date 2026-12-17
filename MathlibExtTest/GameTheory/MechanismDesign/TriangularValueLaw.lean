/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

/-! # Checks for triangular value laws

On the law with top value `3` and scale `1` (atom mass `1/4` at `3`): the sale probability for a
negative price, inside `[0, 3)`, at the atom and above it; the quantile level set on both of its
branches and exactly at the atom mass; the revenue curve on both pieces and at the atom mass; and
the jump of the CDF at the atom.
-/

open MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- Top value `3`, scale `1`: CDF `p / (p + 1)` on `[0, 3)`, atom mass `1/4` at `3`. -/
private noncomputable def tri31 : TriParam := ⟨3, 1, by norm_num, by norm_num⟩

example : IsRegular (triLaw tri31) := isRegular_triLaw _

-- Above the atom mass the curve is `r (1 - q)`; below it the curve is `v q`.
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

-- A negative price, and the price `0`, sell with probability `1`.
example : acceptProb (triLaw tri31) (-2) = 1 := by
  rw [acceptProb_triLaw]; simp [tri31]; norm_num

example : acceptProb (triLaw tri31) 0 = 1 := by
  rw [acceptProb_triLaw]; simp [tri31]

-- Inside `[0, 3)` the price `p` sells with probability `1 / (p + 1)`.
example : acceptProb (triLaw tri31) 1 = 1 / 2 := by
  rw [acceptProb_triLaw]; simp [tri31]; norm_num

-- At the atom the CDF jumps from `3/4` (strict lower tail) to `1`.
example : (triLaw tri31 (Set.Iio 3)).toReal = 3 / 4 := by
  rw [triLaw_Iio_toReal tri31 (by norm_num)]; simp [tri31]; norm_num

example : (triLaw tri31 (Set.Iic 3)).toReal = 1 := by
  rw [triLaw_Iic_toReal tri31 (by norm_num)]; simp [tri31]

-- The quantile level set: `Iic 3` up to the atom mass `1/4` (included), `Iic ((1 - q) / q)` above.
example : {x | (1 / 8 : ℝ) ≤ acceptProb (triLaw tri31) x} = Set.Iic 3 := by
  rw [setOf_le_acceptProb_triLaw tri31 (by norm_num) (by norm_num)]
  congr 1; simp [tri31]; norm_num

example : {x | (1 / 4 : ℝ) ≤ acceptProb (triLaw tri31) x} = Set.Iic 3 := by
  rw [setOf_le_acceptProb_triLaw tri31 (by norm_num) (by norm_num)]
  congr 1; simp [tri31]; norm_num

example : {x | (1 / 2 : ℝ) ≤ acceptProb (triLaw tri31) x} = Set.Iic 1 := by
  rw [setOf_le_acceptProb_triLaw tri31 (by norm_num) (by norm_num)]
  congr 1; simp [tri31]; norm_num

-- The two pieces of the revenue curve meet at the atom mass: `3 · 1/4 = 1 · 3/4`.
example : revenueCurve (triLaw tri31) (1 / 4) = 3 / 4 := by
  rw [revenueCurve_triLaw tri31 (by norm_num) (by norm_num)]
  simp [tri31]; norm_num

-- The scale is not the atom mass: the law with scale `1` has atom `1/4`, not `1`.
example : acceptProb (triLaw tri31) 3 ≠ tri31.r := by
  rw [acceptProb_triLaw]; simp [tri31]
