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
Let $r,\alpha,\beta>0$. A solution consists of two real functions $x,y$ of real time. For every
$t\ge0$ they are nonnegative and satisfy $x'=rx(1-x)-y\sqrt{x}$ and
$y'=-\alpha y+\beta y\sqrt{x}$. Every such solution with $0<x(0)\le1$, $y(0)>0$ and
$(r+2\alpha)\sqrt{x(0)}<y(0)$ has $x(T)=0$ for some $T>0$. For every positive parameter choice
there exists a solution satisfying these initial conditions and hitting the axis in finite time. If
$\alpha<\beta$, this same solution can be chosen not to converge to
$((\alpha/\beta)^2,r\alpha(\beta^2-\alpha^2)/\beta^3)$ as $t\to\infty$.

Source: Kendall H. Bearden and Kwadwo Antwi-Fordjour,
"On a Predator-Prey Model with Square Root Functional Response",
Journal of Applied Nonlinear Dynamics 15 (2026), 401–408,
https://doi.org/10.5890/jand.2026.06.011;
Preprint: Bearden and Antwi-Fordjour, “Comment on predator-prey dynamical behavior and
stability with square root functional response”, arXiv:2307.06793v1, §2, Theorem 2.3 and its
proof, https://arxiv.org/abs/2307.06793v1. The strict extinction threshold is the source’s. This
formulation restricts the initial prey population to at most one and specifies a solution on the
entire forward half-line; the paper does not separately prove that continuation statement. -/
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
