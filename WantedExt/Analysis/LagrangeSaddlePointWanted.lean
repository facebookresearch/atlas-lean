/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.SaddlePoint
public import MathlibExt.Analysis.Convex.LagrangeDuality

namespace MathlibExt.Analysis.Convex.LagrangeDuality

/-- A point in the domain and a nonnegative multiplier form a saddle point of the Lagrangian
if and only if the point is primal feasible and optimal, the multiplier is dual optimal, and
the optimal values agree and are finite. Finiteness is encoded by primal attainment at the
real number `f₀ x`. The finite constraint family may be empty; no convexity is assumed.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§5.4.2 (saddle-point interpretation), for problems without equality constraints,
<https://web.stanford.edu/~boyd/cvxbook/>. -/
public theorem_wanted lagrangian_saddle_iff_primal_dual_optimal_and_value_eq
    {E ι : Type*} [Fintype ι] {D : Set E} {f₀ : E → ℝ} {f : ι → E → ℝ}
    {x : E} {μ : ι → ℝ} (hxD : x ∈ D) (hμ : 0 ≤ μ) :
    IsSaddlePointOn D {η | 0 ≤ η} (lagrangian f₀ f) x μ ↔
      (∀ i, f i x ≤ 0) ∧ primalValue D f₀ f = (f₀ x : EReal) ∧
        dualFunction D f₀ f μ = dualValue D f₀ f ∧ dualValue D f₀ f = primalValue D f₀ f

end MathlibExt.Analysis.Convex.LagrangeDuality
