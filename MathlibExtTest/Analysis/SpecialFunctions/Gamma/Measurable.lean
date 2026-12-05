/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.Measurable

/-! Tests for the measurability of the Gamma function: `fun_prop` uses it inside compositions. -/

namespace MathlibExtTest.Analysis.SpecialFunctions.Gamma.Measurable

example : Measurable fun x : ℝ ↦ Real.Gamma (x ^ 2 + 1) := by
  fun_prop

/-- The Beta function `Γ(a) Γ(b) / Γ(a + b)` is measurable in its two arguments. -/
example : Measurable fun p : ℝ × ℝ ↦ Real.Gamma p.1 * Real.Gamma p.2 / Real.Gamma (p.1 + p.2) := by
  fun_prop

end MathlibExtTest.Analysis.SpecialFunctions.Gamma.Measurable
