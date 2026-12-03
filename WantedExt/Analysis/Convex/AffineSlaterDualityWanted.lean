/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Intrinsic
public import MathlibExt.Analysis.Convex.MixedLagrangeDuality

/-!
# Slater's condition for a convex program with affine equalities

The common effective domain `D` is kept explicitly. The functions in the problem are the
real-valued restrictions of the extended-valued data to `D`; all infima use that domain, so no
arithmetic takes place at `+∞`. In finite dimensions the linear map `A` represents the equality
matrix, including rank-deficient systems. A chosen subset of the inequalities is affine on `D`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§5.2.3, equations (5.25)–(5.27), <https://web.stanford.edu/~boyd/cvxbook/>.
-/

namespace MathlibExt.Analysis.Convex.LagrangeDuality

/-- **Strong duality under the refined Slater condition.** Let `D` be a convex subset of `ℝⁿ`,
and let the objective `f₀` and every inequality function `f i` be convex on `D`. Suppose a point
in the relative interior of `D` satisfies `Ax = b`, satisfies the designated affine inequalities
weakly, and satisfies every other inequality strictly. The mixed dual and primal optimal values
are equal. Unless the dual value is `-∞`, the dual optimum is attained by a nonnegative inequality
multiplier and a free equality multiplier. Taking `affine = ∅` gives the usual strict Slater
condition. -/
public theorem_wanted mixedDualValue_eq_and_attained_of_slater {n m p : ℕ}
    {D : Set (Fin n → ℝ)} {f₀ : (Fin n → ℝ) → ℝ} {f : Fin m → (Fin n → ℝ) → ℝ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) (affine : Set (Fin m))
    (hf₀ : ConvexOn ℝ D f₀) (hf : ∀ i, ConvexOn ℝ D (f i))
    (haff : ∀ i ∈ affine, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, Set.EqOn (f i) g D)
    (hslater : ∃ x ∈ intrinsicInterior ℝ D, A x = b ∧
      (∀ i ∈ affine, f i x ≤ 0) ∧ (∀ i ∉ affine, f i x < 0)) :
    let a := fun x ↦ A x - b
    let d := mixedDualValue D f₀ f a
    d = primalValue {x ∈ D | a x = 0} f₀ f ∧
      (⊥ < d → ∃ (μ : Fin m → ℝ) (ν : Fin p → ℝ), 0 ≤ μ ∧ mixedDualFunction D f₀ f a μ ν = d)

end MathlibExt.Analysis.Convex.LagrangeDuality
