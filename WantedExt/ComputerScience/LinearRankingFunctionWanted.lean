/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LinearLoop.LinearConstraints
public import CSLibExt.Foundations.Semantics.LinearLoop.MultipathTransitions

set_option autoImplicit false

namespace Cslib.Semantics.LinearLoop

open scoped Matrix

/-- **Linear ranking function.** An affine function `ρ x = lam ⬝ᵥ x + lam0` on `ℚ^n`,
with `lam : Fin n → ℚ` and `lam0 : ℚ`, is a linear ranking function (LRF) for a set
`T ⊆ ℚ^{2n}` of transitions if every `z = (x, x') ∈ T` satisfies `0 ≤ ρ x` and
`1 ≤ ρ x - ρ x'`. It is an LRF for a rational linear-constraint loop with transition
polyhedra `Q₁, …, Qₖ` if it is an LRF for each `Qᵢ`, and for the corresponding integer
loop if it is an LRF for each `I(Qᵢ) = Qᵢ ∩ ℤ^{2n}`. The triple bundles the set predicate,
the rational-loop predicate, and the integer-loop predicate with their defining equivalences.

Source: A. M. Ben-Amram and S. Genaim, "Ranking functions for linear-constraint loops",
_Journal of the ACM_ 61(4), Article 26, 2014, https://doi.org/10.1145/2629488, Section 2.3,
Definitions 2.9 and 2.10. -/
public def_wanted LinearRankingFunction {n : ℕ} :
  {P : (Set (Fin n ⊕ Fin n → ℚ) → (Fin n → ℚ) → ℚ → Prop) ×
        (List (LinearConstraintPath n) → (Fin n → ℚ) → ℚ → Prop) ×
        (List (LinearConstraintPath n) → (Fin n → ℚ) → ℚ → Prop) //
    (∀ (T : Set (Fin n ⊕ Fin n → ℚ)) (lam : Fin n → ℚ) (lam0 : ℚ),
      P.1 T lam lam0 ↔
      ∀ z ∈ T, 0 ≤ lam ⬝ᵥ (fun i => z (Sum.inl i)) + lam0 ∧
        1 ≤ (lam ⬝ᵥ (fun i => z (Sum.inl i)) + lam0) - (lam ⬝ᵥ (fun i => z (Sum.inr i)) + lam0)) ∧
    (∀ (paths : List (LinearConstraintPath n)) (lam : Fin n → ℚ) (lam0 : ℚ),
      P.2.1 paths lam lam0 ↔
      ∀ Q ∈ paths, P.1 Q.transitionPolyhedron lam lam0) ∧
    (∀ (paths : List (LinearConstraintPath n)) (lam : Fin n → ℚ) (lam0 : ℚ),
      P.2.2 paths lam lam0 ↔
      ∀ Q ∈ paths, P.1 {z | z ∈ Q.transitionPolyhedron ∧ ∀ (i : Fin n ⊕ Fin n), ∃ k : ℤ, (k : ℚ) =
        z i} lam lam0)}

end Cslib.Semantics.LinearLoop
