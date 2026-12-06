/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarLinearIntegratingFactor
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for uniqueness through an integrating factor

* The constant `1` is the only solution of `y' = 1 - y` on `[0, 1]` with `y 0 = 1`.
* A time-varying coefficient enters through an antiderivative: any solution of `y' = -2 t y` on
  `[0, 1]` vanishing at `0` vanishes.
-/

namespace MathlibExtTest.Analysis.ODE.ScalarLinearIntegratingFactor

open Set MathlibExt.Analysis.ODE

/-- The solution of `y' = 1 - y` on `[0, 1]` with `y 0 = 1` is `1`. -/
example {y : ℝ → ℝ} (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (1 - 1 * y t) (Icc 0 1) t)
    (h0 : y 0 = 1) : EqOn y (fun _ => 1) (Icc 0 1) :=
  eqOn_Icc_of_hasDerivWithinAt_linear (A := fun t => t) (c := fun _ => 1) (k := fun _ => 1)
    (fun t _ => (hasDerivAt_id t).hasDerivWithinAt) hy
    (fun t _ => by simpa using (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℝ))) h0

/-- A time-varying coefficient through its antiderivative: `c t = 2 t` has the antiderivative
`t²`, and the zero function is the solution of `y' = -c t y` vanishing at `0`. -/
example {y : ℝ → ℝ} (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (0 - 2 * t * y t) (Icc 0 1) t)
    (h0 : y 0 = 0) : EqOn y (fun _ => 0) (Icc 0 1) :=
  eqOn_Icc_of_hasDerivWithinAt_linear (A := fun t => t ^ 2) (c := fun t => 2 * t)
    (k := fun _ => 0) (fun t _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt) hy
    (fun t _ => by simpa using (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ))) h0

end MathlibExtTest.Analysis.ODE.ScalarLinearIntegratingFactor
