/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Lobachevsky.FiveTerm

open Complex MathlibExt.Complex

namespace MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky.FiveTerm

/-- The five-term relation at `z = i`, `w = -1`. -/
example : lobachevskyTriangle 1 I⁻¹ (-1)⁻¹ - lobachevskyTriangle 1 I (-1) +
    lobachevskyTriangle 0 I (-1) - lobachevskyTriangle 0 1 (-1) + lobachevskyTriangle 0 1 I = 0 :=
  lobachevskyTriangle_five_term I_ne_zero (by norm_num)

/-- The general statement, rearranged; only `z ≠ 0` and `w ≠ 0` are needed. -/
example {z w : ℂ} (hz0 : z ≠ 0) (hw0 : w ≠ 0) :
    lobachevskyTriangle 0 1 z + lobachevskyTriangle 0 z w =
      lobachevskyTriangle 0 1 w + lobachevskyTriangle 1 z w - lobachevskyTriangle 1 z⁻¹ w⁻¹ := by
  linarith [lobachevskyTriangle_five_term hz0 hw0]

/-- A degenerate case: for `w = z` the relation holds with three vanishing terms. -/
example {z : ℂ} (hz0 : z ≠ 0) :
    lobachevskyTriangle 1 z⁻¹ z⁻¹ - lobachevskyTriangle 1 z z + lobachevskyTriangle 0 z z -
      lobachevskyTriangle 0 1 z + lobachevskyTriangle 0 1 z = 0 :=
  lobachevskyTriangle_five_term hz0 hz0

end MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky.FiveTerm
