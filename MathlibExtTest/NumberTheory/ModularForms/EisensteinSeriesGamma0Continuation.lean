/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Continuation

/-! Tests for `MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Continuation`. -/

namespace EisensteinSeriesGamma0ContinuationTest

#check @MetaMathlibExt.exists_eisensteinSeriesGamma0_continuation

-- Off the upper half-plane both primed functions take the value `0`.
example (s : ℂ) : MetaMathlibExt.epsteinZeta' 0 s = 0 := by
  simp [MetaMathlibExt.epsteinZeta']

example (s : ℂ) : MetaMathlibExt.completedEpsteinZeta' 0 s = 0 := by
  simp [MetaMathlibExt.completedEpsteinZeta']

-- At level one the continuation is half the Epstein zeta function.
example (z s : ℂ) :
    MetaMathlibExt.eisensteinSeriesGamma0Cont 1 z s = 1 / 2 * MetaMathlibExt.epsteinZeta' z s := by
  simp [MetaMathlibExt.eisensteinSeriesGamma0Cont]

-- At level one, `z = i` and `s = 0`, outside the region of convergence: the only divisor is `1`
-- and `Z(i, 0) = -1` (`epsteinZeta_zero`), so the continuation is `-1/2`.
example : MetaMathlibExt.eisensteinSeriesGamma0Cont 1 Complex.I 0 = -(1 / 2 : ℂ) := by
  have hI : (0 : ℝ) < Complex.I.im := by simp
  simp [MetaMathlibExt.eisensteinSeriesGamma0Cont, MetaMathlibExt.epsteinZeta'_of_pos hI,
    MetaMathlibExt.epsteinZeta_zero]

end EisensteinSeriesGamma0ContinuationTest
