/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Lobachevsky.FiveTerm

open Complex

namespace MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky.FiveTerm

/-- The five-term relation at `z = i`, `w = -1`. -/
example : lobachevskyTriangle 1 I⁻¹ (-1)⁻¹ - lobachevskyTriangle 1 I (-1) +
    lobachevskyTriangle 0 I (-1) - lobachevskyTriangle 0 1 (-1) + lobachevskyTriangle 0 1 I = 0 :=
  lobachevskyTriangle_five_term I_ne_zero (by simp [Complex.ext_iff]) (by norm_num) (by norm_num)
    (by simp [Complex.ext_iff])

/-- The general statement, rearranged. -/
example {z w : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwz : w ≠ z) :
    lobachevskyTriangle 0 1 z + lobachevskyTriangle 0 z w =
      lobachevskyTriangle 0 1 w + lobachevskyTriangle 1 z w - lobachevskyTriangle 1 z⁻¹ w⁻¹ := by
  linarith [lobachevskyTriangle_five_term hz0 hz1 hw0 hw1 hwz]

end MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky.FiveTerm
