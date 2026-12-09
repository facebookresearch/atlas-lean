/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Convex.LinearProgrammingValueSensitivity

public section

namespace WantedExt.Geometry.LinearProgrammingValueDifferentiabilityWanted

open scoped Matrix

/-- **Differentiability of the LP value function and shadow prices.** Let `V(d)` be the
extended-real supremum of `cᵀx` over `x ≥ 0` and `Ax ≤ d`. If `b` is in the interior of
the set where `V` is finite and the real value function is differentiable at `b`, every
optimal dual vector equals its Euclidean gradient, and an optimal dual vector exists uniquely.
Dual feasibility means `y ≥ 0` and `Aᵀy ≥ c`; dual optimality minimizes `bᵀy`.

The finite-domain condition excludes both infinities before using `EReal.toReal`.
`WithLp.toLp 2` identifies coordinate vectors with Euclidean space, and `WithLp.ofLp`
returns the gradient's coordinates. The value is the same supremum as in
`MathlibExt.Analysis.Convex.LPDuality.lp_value_le_add_optimal_dual_dot`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, §5.6.3, formula (5.58), in LP maximization form.
https://web.stanford.edu/~boyd/cvxbook/ -/
theorem_wanted lp_optimal_dual_eq_gradient_and_unique {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    let V (d : Fin m → ℝ) : EReal :=
      ⨆ x : {x : Fin n → ℝ // 0 ≤ x ∧ A.mulVec x ≤ d}, (↑(c ⬝ᵥ x.val) : EReal)
    let v (d : EuclideanSpace ℝ (Fin m)) : ℝ := (V (WithLp.ofLp d)).toReal
    let OptimalDual (y : Fin m → ℝ) : Prop :=
      0 ≤ y ∧ c ≤ Aᵀ.mulVec y ∧
        ∀ z : Fin m → ℝ, 0 ≤ z → c ≤ Aᵀ.mulVec z → b ⬝ᵥ y ≤ b ⬝ᵥ z
    ∀ (hfinite : b ∈ interior {d : Fin m → ℝ | V d ≠ ⊥ ∧ V d ≠ ⊤})
      (hdiff : DifferentiableAt ℝ v (WithLp.toLp 2 b)),
      (∀ y : Fin m → ℝ, OptimalDual y →
        y = WithLp.ofLp (gradient v (WithLp.toLp 2 b))) ∧
      ∃! y : Fin m → ℝ, OptimalDual y

end WantedExt.Geometry.LinearProgrammingValueDifferentiabilityWanted
