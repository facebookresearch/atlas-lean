/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Prod

/-! # State observability in a linear flowsheet -/

public section

namespace WantedExt.Probability.StateObservability

/-- Let `A` and `H` be real linear maps giving the balances and meter readings of a
flowsheet on a finite-dimensional real vector space `V`, and put `M x = (A x, H x)`.
Suppose `M x₀ = d`. The set of all solutions is `x₀ + ker M`. For a real linear
functional `ℓ`, every solution `x` has `ℓ x = ℓ x₀` if and only if `ker M ⊆ ker ℓ`.
The solution set here is the whole affine fibre, with no nonnegativity constraint.

For background on matrix kernels: J. Lebl, *Notes on Diffy Qs: Differential Equations
for Engineers*, edition 6, version 6.11, Appendix A.4.2, the kernel of a matrix,
https://www.jirka.org/diffyqs/. -/
public theorem_wanted linearFlowsheetObservability
    {V B R : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup R] [Module ℝ R]
    (A : V →ₗ[ℝ] B) (H : V →ₗ[ℝ] R) (d : B × R) (x₀ : V)
    (h₀ : (A.prod H) x₀ = d) (ℓ : V →ₗ[ℝ] ℝ) :
    {x : V | (A.prod H) x = d} =
      (fun v => x₀ + v) '' (LinearMap.ker (A.prod H) : Set V) ∧
    ((∀ x : V, (A.prod H) x = d → ℓ x = ℓ x₀) ↔
      LinearMap.ker (A.prod H) ≤ LinearMap.ker ℓ)

end WantedExt.Probability.StateObservability
