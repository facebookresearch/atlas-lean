/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF

/-! # Regression checks for the long-ascent generating-function equations -/

namespace MetaMathlibExt

open SkewDyckStep

local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))
local notation "𝒕" => PowerSeries.C (Polynomial.X : Polynomial ℤ)

-- Two disjoint runs count twice; a run of length five counts only once.
example : skewLongAscents (augmentKDyckWord 2 [true, true, false, true, true, false]) = 2 := by
  decide

example : skewLongAscents (augmentKDyckWord 2 [true, true, true, true, false, false]) = 1 := by
  decide

example : kBoxLongAscentGF 1 = 𝒙 * augmentedKDyckLongAscentGF 2 *
    (augmentedKDyckLongAscentGF 2 - 1 + 𝒕) := by
  simpa only [pow_one] using kBoxLongAscentGF_functional_equations.1 1 (by decide)

example : augmentedKDyckLongAscentGF 2 = 1 + 𝒙 * augmentedKDyckLongAscentGF 2 ^ 2 *
    (augmentedKDyckLongAscentGF 2 - 1 + 𝒕) :=
  kBoxLongAscentGF_functional_equations.2 2 (by decide)

private theorem constantCoeff_augmented_two :
    PowerSeries.constantCoeff (augmentedKDyckLongAscentGF 2) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, augmentedKDyckLongAscentGF,
    PowerSeries.coeff_mk, augmentedKDyckPaths_zero, Finset.sum_singleton]
  simp [skewLongAscents]

-- In size one, the empty subpath in the distinguished position contributes a factor of t.
example : PowerSeries.coeff 1 (kBoxLongAscentGF 1) = Polynomial.X := by
  rw [kBoxLongAscentGF_functional_equations.1 1 (by decide), pow_one, mul_assoc,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [constantCoeff_augmented_two]

example : PowerSeries.coeff 1 (augmentedKDyckLongAscentGF 2) = Polynomial.X := by
  rw [kBoxLongAscentGF_functional_equations.2 2 (by decide), mul_assoc, map_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [constantCoeff_augmented_two]

end MetaMathlibExt
