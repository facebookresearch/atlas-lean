/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.KissingNumberFiveFortyLeSphericalCodeMaximumFiveHalf
import Mathlib.Tactic.NormNum

/-!
# Tests for forty points in a five-dimensional kissing configuration

Corollaries of the lower bound `40 ≤ sphericalCodeMaximum 5 (1/2)`: the five-dimensional
kissing number exceeds the trivial antipodal bound and rules out all smaller values, and the
attained maximum is realized by a configuration with at least forty points.

## References

* P. Boyvalenkov, S. Dodunekov and O. Musin, *A survey on the kissing numbers*, Serdica Math. J.
  **38** (2012), 507–522. <https://arxiv.org/abs/1507.03631>
-/

namespace MathlibExtTest.Geometry.KissingNumberFiveFortyLeSphericalCodeMaximumFiveHalf

open MathlibExt.Geometry.SphericalCode

-- The five-dimensional kissing number exceeds the two-point antipodal bound.
example : 2 < sphericalCodeMaximum 5 (1 / 2) := by
  calc (2 : ℕ∞) < 40 := by decide
    _ ≤ sphericalCodeMaximum 5 (1 / 2) := forty_le_sphericalCodeMaximum_five_half

-- No value below forty can be the maximum: thirty-nine is already exceeded.
example : 39 < sphericalCodeMaximum 5 (1 / 2) := by
  calc (39 : ℕ∞) < 40 := by decide
    _ ≤ sphericalCodeMaximum 5 (1 / 2) := forty_le_sphericalCodeMaximum_five_half

-- The attained maximum is realized by a configuration with at least forty points.
example : ∃ C : Finset (EuclideanSpace ℝ (Fin 5)),
    IsSphericalCode (1 / 2) C ∧ 40 ≤ (C.card : ℕ∞) := by
  obtain ⟨C, hC, hcard⟩ := exists_card_eq_sphericalCodeMaximum 5 (s := 1 / 2) (by norm_num)
  refine ⟨C, hC, ?_⟩
  rw [hcard]
  exact forty_le_sphericalCodeMaximum_five_half

end MathlibExtTest.Geometry.KissingNumberFiveFortyLeSphericalCodeMaximumFiveHalf
