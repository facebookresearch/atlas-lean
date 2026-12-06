/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Cone.InnerDual

/-! # Weak and strong duality for conic programs -/

namespace WantedExt.Analysis.ConicProgramsDualityWanted

open Set
open scoped InnerProductSpace

/-- For the standard-form conic program in finite-dimensional real inner-product spaces,
minimizing `⟪c, x⟫` subject to `x ∈ K` and `A x = b`, every primal feasible point has
objective at least `⟪b, y⟫` for every dual feasible `y`. Dual feasibility means that
`c - A.adjoint y` lies in the dual cone `K*`, whose members have nonnegative inner product
with all points of `K`. If the primal value is finite (the infimum is the real number `v`)
and some equality-feasible point lies in the interior of `K`, then the dual optimum is
attained and equals `v`: `v` is the greatest attained dual objective. No primal minimizer
or rank condition on `A` is assumed. The nonnegative orthant (linear programming) and the
positive semidefinite cone with the trace inner product (semidefinite programming) are
instances of this setting.

Here Mathlib's `ProperCone` is a closed convex cone containing zero; it is not assumed
salient and may have empty interior.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, <https://web.stanford.edu/~boyd/cvxbook/>, §5.9.1 (generalized inequalities: weak
duality and Slater's condition). -/
public theorem_wanted conic_programs_weak_and_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : ProperCone ℝ E) (A : E →ₗ[ℝ] F) (b : F) (c : E) :
    let primal : Set E := {x | x ∈ K ∧ A x = b}
    let dual : Set F := {y | c - A.adjoint y ∈ ProperCone.innerDual (K : Set E)}
    (∀ x ∈ primal, ∀ y ∈ dual, ⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ) ∧
      (∀ v : ℝ, IsGLB ((fun x : E => ⟪c, x⟫_ℝ) '' primal) v →
        (∃ x ∈ interior (K : Set E), A x = b) →
        IsGreatest ((fun y : F => ⟪b, y⟫_ℝ) '' dual) v)

end WantedExt.Analysis.ConicProgramsDualityWanted
