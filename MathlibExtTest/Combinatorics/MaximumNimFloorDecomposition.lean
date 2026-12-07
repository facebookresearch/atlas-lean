/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MaximumNimFloorDecomposition

/-! # Tests for `MathlibExt.Combinatorics.MaximumNimFloorDecomposition` -/

namespace MathlibExtTest.MaximumNimFloorDecomposition

open MetaMathlibExt

-- With `n = 7 = 3 * 2 + 1` and `i = n`, the indices are `14` and `9`.
-- The floor reduction sends `14` to `9`, where the multiple rule gives `3`.
example :
    maximumNimGrundy (· / 3) (7 * 3 - 7) = 3 ∧
      maximumNimGrundy (· / 3) ((7 - 2) * 3 - (1 + 7 - 7 / 3)) = 3 := by
  change maximumNimGrundy (· / 3) 14 = 3 ∧ maximumNimGrundy (· / 3) 9 = 3
  have h9 : maximumNimGrundy (· / 3) 9 = 3 :=
    maximumNimGrundy_div_eq_of_dvd 3 9 (by decide) (by decide) (by decide)
  exact ⟨(maximumNimGrundy_eq_F_of_not_dvd 3 14 (by decide) (by decide)).trans h9, h9⟩

-- Without the parentheses the same data give `19`, reducing to `12` with value `4`.
example : maximumNimGrundy (· / 3) ((7 - 2) * 3 - 1 + 7 - 7 / 3) = 4 := by
  change maximumNimGrundy (· / 3) 19 = 4
  calc
    maximumNimGrundy (· / 3) 19 = maximumNimGrundy (· / 3) 12 :=
      maximumNimGrundy_eq_F_of_not_dvd 3 19 (by decide) (by decide)
    _ = 4 := maximumNimGrundy_div_eq_of_dvd 3 12 (by decide) (by decide) (by decide)

-- A client of the public theorem at the smallest divisor, with zero remainder and quotient.
example : maximumNimGrundy (· / 2) 3 = maximumNimGrundy (· / 2) 1 :=
  maximumNimGrundy_mul_sub_eq_decomposition 2 2 1 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end MathlibExtTest.MaximumNimFloorDecomposition
