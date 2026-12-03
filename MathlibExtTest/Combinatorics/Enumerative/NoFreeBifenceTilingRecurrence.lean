/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.NoFreeBifenceTilingRecurrence

namespace MetaMathlibExt

-- Direct enumerations: 1 + 2 tilings at size two, and 1 + 4 + 2 at size three.
-- Distinct weights detect an interchange of the even and odd coefficients.
example : noFreeBifenceTilingSum (2 : ℚ) 3 0 = 1 := by simp
example : noFreeBifenceTilingSum (2 : ℚ) 3 1 = 4 := by norm_num
example : noFreeBifenceTilingSum (2 : ℚ) 3 2 = 48 := by
  norm_num [noFreeBifenceTilingSum_two]
example : noFreeBifenceTilingSum (2 : ℚ) 3 3 = 248 := by
  norm_num [noFreeBifenceTilingSum_three]

-- The boundary case n = 2 must use the empty-board initial value.
example : noFreeBifenceTilingSum (2 : ℚ) 3 2 =
    (21 / 2) * noFreeBifenceTilingSum 2 3 1 + 6 * noFreeBifenceTilingSum 2 3 0 := by
  have h := noFreeBifenceTilingSum_rec (a := (2 : ℚ)) (b := 3) (by norm_num) (by norm_num)
    (n := 2) (by decide)
  norm_num [Nat.even_iff] at h ⊢
  exact h

example : noFreeBifenceTilingSum (2 : ℚ) 3 3 =
    (14 / 3) * noFreeBifenceTilingSum 2 3 2 + 6 * noFreeBifenceTilingSum 2 3 1 := by
  have h := noFreeBifenceTilingSum_rec (a := (2 : ℚ)) (b := 3) (by norm_num) (by norm_num)
    (n := 3) (by decide)
  norm_num [Nat.even_iff] at h ⊢
  exact h

end MetaMathlibExt
