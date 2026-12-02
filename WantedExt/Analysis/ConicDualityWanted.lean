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

namespace WantedExt.Analysis.ConicDualityWanted

open Set
open scoped InnerProductSpace

/-- For the standard-form cone program in finite-dimensional real inner-product spaces,
minimizing `⟪c, x⟫` subject to `x ∈ K` and `A x = b`, every primal feasible point has
objective at least `⟪b, y⟫` for every dual feasible `y`. Dual feasibility means that
`c - A.adjoint y` belongs to the dual cone, whose members have nonnegative inner product
with all points of `K`. If an equality-feasible point lies in the interior of `K` and the
primal infimum is the real number `v`, then `v` is the greatest attained dual objective.
No primal minimizer or rank condition on `A` is assumed.

Here Mathlib's `ProperCone` is a closed convex cone containing zero. It need not be salient
(it may contain a line) or have nonempty interior. Boyd and Vandenberghe,
[*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), §2.4.1,
p. 43, call a cone pointed when it contains no line. Their §5.9.1 and Example 5.12,
pp. 264–266, give the standard-form dual and the Slater condition in their proper-cone
setting. This declaration states the result for closed convex cones containing zero. -/
public theorem_wanted conic_weak_and_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : ProperCone ℝ E) (A : E →ₗ[ℝ] F) (b : F) (c : E) :
    let primal : Set E := {x | x ∈ K ∧ A x = b}
    let dual : Set F := {y | c - A.adjoint y ∈ ProperCone.innerDual (K : Set E)}
    (∀ x ∈ primal, ∀ y ∈ dual, ⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ) ∧
      (∀ v : ℝ, IsGLB ((fun x : E => ⟪c, x⟫_ℝ) '' primal) v →
        (∃ x ∈ interior (K : Set E), A x = b) →
        IsGreatest ((fun y : F => ⟪b, y⟫_ℝ) '' dual) v)

end WantedExt.Analysis.ConicDualityWanted
