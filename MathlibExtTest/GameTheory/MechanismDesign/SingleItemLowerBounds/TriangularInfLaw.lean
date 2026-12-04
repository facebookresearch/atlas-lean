/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Every price `p ≥ 0` sells with probability `1 / (p + 1)`; at `p = 1` that is `1 / 2`.
example : triangularInfLaw.real (Ici 1) = 1 / 2 := by
  rw [triangularInfLaw_real_Ici (by norm_num)]; norm_num

-- No atoms: the CDF and its left limit agree.
example (t : ℝ) (ht : 0 ≤ t) :
    triangularInfLaw.real (Iic t) = triangularInfLaw.real (Iio t) := by
  rw [triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht]

-- Support `[0, ∞)`: no mass below `0`.
example : triangularInfLaw.real (Iio 0) = 0 := triangularInfLaw_real_Iio_of_nonpos le_rfl

-- Every price earns strictly less than `1`, but prices approach it: the supremum is not attained.
example (p : ℝ) (hp : 0 ≤ p) : p * triangularInfLaw.real (Ici p) < 1 := by
  rw [triangularInfLaw_real_Ici hp]
  rw [mul_one_div, div_lt_one (by linarith)]; linarith

example : (99 : ℝ) / 100 < 100 * triangularInfLaw.real (Ici 100) := by
  rw [triangularInfLaw_real_Ici (by norm_num)]; norm_num

example : IsRegular triangularInfLaw := isRegular_triangularInfLaw

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isRegular_triangularInfLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRegular_triangularInfLaw


end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
