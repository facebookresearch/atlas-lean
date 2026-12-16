/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3DivF1CubeTwoDissection

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3DivF1CubeTwoDissection

open MetaMathlibExt PowerSeries

local notation "𝔣" => qEulerProduct

-- Restoring the unit denominator recovers the quotient form of the dissection.
example :
    𝔣 3 =
      𝔣 1 ^ 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 3 * invOfUnit (𝔣 2 ^ 9 * 𝔣 12 ^ 2) 1 +
        3 * X * 𝔣 1 ^ 3 * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 4 *
          invOfUnit (𝔣 2 ^ 9 * 𝔣 12 ^ 2) 1 := by
  have cancel (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) : invOfUnit F 1 * F = 1 :=
    invOfUnit_mul _ _ hF
  have hJ := cancel (𝔣 2 ^ 9 * 𝔣 12 ^ 2)
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  have unit (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) : IsUnit F :=
    isUnit_iff_constantCoeff.mpr (hF ▸ isUnit_one)
  have hden := unit (𝔣 2 ^ 9 * 𝔣 12 ^ 2)
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  apply hden.mul_left_inj.mp
  linear_combination f3_div_f1_cube_two_dissection -
    (𝔣 1 ^ 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 3 +
      3 * X * 𝔣 1 ^ 3 * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 4) * hJ

-- By the dissection, the difference is `3X` times a series with constant term 1,
-- so its degree-one coefficient is 3.
example : coeff 1 (𝔣 3 * 𝔣 2 ^ 9 * 𝔣 12 ^ 2 - 𝔣 1 ^ 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 3) = 3 := by
  let F := 3 * (𝔣 1 ^ 3 * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 4)
  have h : 𝔣 3 * 𝔣 2 ^ 9 * 𝔣 12 ^ 2 - 𝔣 1 ^ 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 3 = X ^ 1 * F := by
    rw [f3_div_f1_cube_two_dissection]
    dsimp [F]
    ring
  rw [h, coeff_X_pow_mul F 1 0, coeff_zero_eq_constantCoeff]
  simp (disch := decide) [F, constantCoeff_qEulerProduct,
    show constantCoeff (3 : ℤ⟦X⟧) = 3 from rfl]

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3DivF1CubeTwoDissection
