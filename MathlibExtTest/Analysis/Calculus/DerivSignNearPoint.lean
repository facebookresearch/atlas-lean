/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for the sign of `f x - f x₀` near a point where the derivative does not vanish

* The exponential has derivative `1 > 0` at `0`: `exp 0 < exp x` for small `x > 0`, and
  `exp x < exp 0` for small `x < 0`.
* `x ↦ -x` has derivative `-1 < 0` at `0`: `-x < -0` for small `x > 0`, and `-0 < -x` for small
  `x < 0`.
-/

namespace MathlibExtTest.Analysis.Calculus.DerivSignNearPoint

open Filter Topology MathlibExt.Analysis.Calculus

example : (∀ᶠ x in 𝓝[>] (0 : ℝ), Real.exp 0 < Real.exp x) ∧
    ∀ᶠ x in 𝓝[<] (0 : ℝ), Real.exp x < Real.exp 0 :=
  eventually_lt_of_hasDerivAt_pos (Real.hasDerivAt_exp 0) (Real.exp_pos 0)

example : (∀ᶠ x in 𝓝[>] (0 : ℝ), -x < -(0 : ℝ)) ∧ ∀ᶠ x in 𝓝[<] (0 : ℝ), -(0 : ℝ) < -x :=
  eventually_lt_of_hasDerivAt_neg (hasDerivAt_neg (0 : ℝ)) (by norm_num)

end MathlibExtTest.Analysis.Calculus.DerivSignNearPoint
