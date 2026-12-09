/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Finite-time prey extinction under a square-root functional response -/

@[expose] public section

namespace WantedExt.Biology.SquareRootPreyExtinctionWanted

open Filter Topology

def IsSolution (r α β : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    0 ≤ x t ∧ 0 ≤ y t ∧
      HasDerivAt x (r * x t * (1 - x t) - y t * Real.sqrt (x t)) t ∧
      HasDerivAt y (-α * y t + β * y t * Real.sqrt (x t)) t

/-- **Finite-time prey extinction under a square-root functional response.**
For positive parameters `r`, `α`, and `β`, consider nonnegative solutions of
`x' = r * x * (1 - x) - y * √x` and `y' = -α * y + β * y * √x`.
Here solutions are real-time trajectories satisfying both derivative equations and
nonnegativity for every `t ≥ 0`; no positivity after the initial time is assumed.
If `0 < x(0) ≤ 1`, `y(0) > 0`, and `(r + 2 * α) * √x(0) < y(0)`, then
`x(T) = 0` for some finite `T > 0`.
For every such parameter choice, at least one solution with these initial conditions
exists and hits the predator axis in finite time. When `α < β`, such a solution
can be chosen not to converge to
`P₂ = ((α / β)^2, r * α * (β^2 - α^2) / β^3)` as `t → ∞`.
This failure of global attraction rules out global asymptotic stability on the
open quadrant, including parameter choices with `α / β > 1 / √3`.

Source: Kendall H. Bearden and Kwadwo Antwi-Fordjour,
"On a Predator-Prey Model with Square Root Functional Response",
Journal of Applied Nonlinear Dynamics 15 (2026), 401–408,
https://doi.org/10.5890/jand.2026.06.011;
arXiv:2307.06793, Section 2, Theorem 2.3 and Remark 2.1,
https://doi.org/10.48550/arXiv.2307.06793. -/
public theorem_wanted finite_time_prey_extinction
    (r α β : ℝ) (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    (∀ (x y : ℝ → ℝ)
      (hsol : IsSolution r α β x y)
      (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 < y 0)
      (hthreshold : (r + 2 * α) * Real.sqrt (x 0) < y 0),
      ∃ T : ℝ, 0 < T ∧ x T = 0) ∧
    (∃ x y : ℝ → ℝ,
      IsSolution r α β x y ∧
      0 < x 0 ∧ x 0 ≤ 1 ∧ 0 < y 0 ∧
      (r + 2 * α) * Real.sqrt (x 0) < y 0 ∧
      (∃ T : ℝ, 0 < T ∧ x T = 0) ∧
      (α < β →
        ¬ Tendsto (fun t => (x t, y t)) atTop
          (𝓝 (((α / β) ^ 2, r * α * (β ^ 2 - α ^ 2) / β ^ 3) : ℝ × ℝ))))

end WantedExt.Biology.SquareRootPreyExtinctionWanted
