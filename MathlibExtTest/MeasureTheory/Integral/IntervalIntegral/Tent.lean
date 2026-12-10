/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntervalIntegral.Tent

/-! Tests: the tent on `[1, 3]` has value `1` at its apex `2` and `0` at `0`, and its integral over
`[0, 4]` is positive. -/

namespace MathlibExtTest.MeasureTheory.Tent

open MathlibExt.MeasureTheory.Tent

example : tent 1 2 2 = 1 := by norm_num [tent]

example : tent 1 2 0 = 0 := tent_eq_zero_of_le (by norm_num)

example : 0 < ∫ x in (0 : ℝ)..4, tent 1 2 x := integral_tent_pos (by norm_num) two_pos (by norm_num)

end MathlibExtTest.MeasureTheory.Tent
