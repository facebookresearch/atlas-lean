/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.CauchyRiemannAtPoint
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the Cauchy–Riemann equations at a point

The identity map, whose partial derivatives are `1` and `I`, and the square map at any point.
-/

namespace MathlibExtTest.Analysis.Complex.CauchyRiemannAtPoint

open MetaMathlibExt _root_.Complex

example (z₀ : ℂ) : ∃ fx fy : ℂ,
    HasDerivAt (fun x : ℝ => (x : ℂ) + z₀.im * I) fx z₀.re ∧
    HasDerivAt (fun y : ℝ => (z₀.re : ℂ) + y * I) fy z₀.im ∧
    fx = -I * fy ∧ (1 : ℂ) = fx ∧ fx.re = fy.im ∧ fy.re = -fx.im :=
  cauchy_riemann_of_hasDerivAt (hasDerivAt_id z₀)

example (z₀ : ℂ) : ∃ fx fy : ℂ,
    HasDerivAt (fun x : ℝ => ((x : ℂ) + z₀.im * I) ^ 2) fx z₀.re ∧
    HasDerivAt (fun y : ℝ => ((z₀.re : ℂ) + y * I) ^ 2) fy z₀.im ∧
    fx = -I * fy ∧ ((2 : ℕ) : ℂ) * z₀ ^ (2 - 1) = fx ∧ fx.re = fy.im ∧ fy.re = -fx.im :=
  cauchy_riemann_of_hasDerivAt (f := fun z : ℂ => z ^ 2) (hasDerivAt_pow 2 z₀)

end MathlibExtTest.Analysis.Complex.CauchyRiemannAtPoint
