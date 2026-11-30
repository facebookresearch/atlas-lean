/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound

/-! Tests for `MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound`. -/

open Complex

namespace GammaStripUpperBoundTest

#check @Complex.exists_norm_Gamma_le_mul_rpow_mul_exp
#check @Complex.norm_Gamma_le_Gamma_re

/-- On the strip `1 ≤ Re s ≤ 2`, `Γ` decays like `e^{-π|t|/2}` up to a power of `|t|`. -/
example : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
    ‖Gamma s‖ ≤ C * |s.im| ^ A * Real.exp (-(Real.pi / 2) * |s.im|) :=
  exists_norm_Gamma_le_mul_rpow_mul_exp 1 2 (by norm_num)

/-- `‖Γ(s)‖ ≤ Γ(Re s)` at `s = 1 + i`. -/
example : ‖Gamma (1 + I)‖ ≤ Real.Gamma 1 := by
  simpa using norm_Gamma_le_Gamma_re (s := 1 + I) (by simp)

end GammaStripUpperBoundTest
