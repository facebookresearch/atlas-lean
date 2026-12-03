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

end EisensteinSeriesGamma0ContinuationTest
