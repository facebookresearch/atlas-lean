/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.IrreducibleStateSpaces

/-!
# Decomposed state spaces and irreducible state spaces of stochastic reaction networks

Gupta and Khammash split the species of a stochastic reaction network into bounded, free and
restricted species, write its state space as the product of a finite set of bounded states and the
graph of an affine map from the free to the restricted species, remove the restricted species, and
read the closed communication classes of the resulting network off its birth-cascade tree. This
file states the decomposition (Proposition 3.2), the reduction (Section 4.1 and Proposition 4.2)
and the identification (Theorem 4.4). The objects are defined in
`Domains/Biology/Biophysics/IrreducibleStateSpaces.lean`, which also proves positive additivity of
reachability (Proposition 2.2).

## References

* A. Gupta and M. Khammash, "Computational identification of irreducible state-spaces for
  stochastic reaction networks", SIAM J. Appl. Dyn. Syst. 17 (2018) 1213–1266,
  https://doi.org/10.1137/17M1134299; numbering of arXiv:1505.06594v5.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.IrreducibleStateSpacesWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Biophysics.IrreducibleStateSpaces

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

open Classical in
/-- **Decomposed state space and the reduced network** (Gupta and Khammash, Proposition 3.2,
Section 4.1 and Proposition 4.2). Let `N` be a reaction network started at `x₀`, with state space
`ℰ₀`, in which no conservation relation couples bounded with unbounded species (Assumption 3.1).
Let `Df` be an admissible set of free species (the set `ℐ_f` of (3.34)), the remaining unbounded
species being restricted, and let `φ` be the affine map that the conservation relations among the
unbounded species give for the restricted copy numbers in terms of the free ones ((3.38)).

1. *(Proposition 3.2.)* A state `x ∈ ℕ^S` lies in `ℰ₀` exactly when its bounded part lies in the
   finite set `ℰ_b` of bounded states and its restricted part is `φ` of its free part: `ℰ₀` is
   `ℰ_b × Φ`, with `Φ` the graph of `φ` on `ℕ^{Df}` (the points of the graph with natural restricted
   coordinates).
2. *(Section 4.1 and Proposition 4.2.)* Suppose further that the propensities `λ` are of
   mass-action type on `ℰ₀` (`λ_k(x) > 0` exactly when `x ≥ src k`; Assumption 2.1) and that
   `φ(x) = F₀ + F₁ x` with natural `F₀` and `F₁` is compatible with the network (Assumption 4.1).
   Then the reduced network, which keeps the bounded and free species with propensities
   `λ̃_k(x_b, x_f) = λ_k(x_b, x_f, φ(x_f))`, has mass-action-type propensities on `ℰ_b × ℕ^{Df}`,
   its state space (from the bounded and free parts of `x₀`) is `ℰ_b × ℕ^{Df}`, and for every
   `F ⊆ ℰ_b` and `G ⊆ ℕ^{Df}`, `F × G` is an irreducible state space of the reduced network if and
   only if `F × Φ_G` is an irreducible state space of `N`, where `Φ_G` is the graph of `φ` over
   `G`.

The source states Proposition 4.2 as "Assume that the affine map `φ`, given by (3.38)", and its
Section 4.1 introduces compatibility as the condition under which the reduced network satisfies
Assumption 2.1 with state space `ℰ_b × ℕ^{d_f}`; Section 4 assumes Assumption 2.1 for `N`
throughout. -/
theorem_wanted mem_stateSpace_iff_and_reducedNetwork (N : ReactionNetwork S ρ)
    (lam : ρ → (S → ℕ) → ℝ) (x₀ : S → ℕ) (hmix : NoMixedConservation N) (Df : Finset S)
    (hDf : IsFreeSpeciesSet N Df) (φ : (FreeSpecies Df → ℝ) → (RestrictedSpecies N Df → ℝ))
    (hφ : IsRestrictedSpeciesMap N x₀ Df φ) :
    (∀ x : S → ℕ, x ∈ stateSpace N x₀ ↔
      (fun b : BoundedSpecies N => x b) ∈ boundedStateSet N x₀ ∧
        (fun r : RestrictedSpecies N Df => (x r : ℝ)) = φ (fun f => (x f : ℝ))) ∧
    ∀ (F₀ : RestrictedSpecies N Df → ℕ) (F₁ : RestrictedSpecies N Df → FreeSpecies Df → ℕ),
      (∀ xf, φ xf = fun r => (F₀ r : ℝ) + ∑ f, (F₁ r f : ℝ) * xf f) →
      IsMassActionType N lam (stateSpace N x₀) → IsCompatible N F₀ F₁ →
      IsMassActionType (reducedNetwork N Df) (reducedPropensity lam F₀ F₁)
          (productStates (boundedStateSet N x₀)) ∧
        stateSpace (reducedNetwork N Df) (reducedInit x₀) =
          productStates (boundedStateSet N x₀) ∧
        ∀ F ⊆ boundedStateSet N x₀, ∀ G : Set (FreeSpecies Df → ℕ),
          IsIrreducibleStateSpace (reducedNetwork N Df) (reducedPropensity lam F₀ F₁)
              (productStates (boundedStateSet N x₀))
              {u | (fun b => u (.inl b)) ∈ F ∧ (fun f => u (.inr f)) ∈ G} ↔
            IsIrreducibleStateSpace N lam (stateSpace N x₀)
              {x | (fun b : BoundedSpecies N => x b) ∈ F ∧ (fun f : FreeSpecies Df => x f) ∈ G ∧
                (fun r : RestrictedSpecies N Df => (x r : ℝ)) = φ (fun f => (x f : ℝ))}

open Classical in
/-- **Irreducible state spaces from the birth-cascade tree** (Gupta and Khammash, Theorem 4.4).
Let `N` be a reaction network started at `x₀` with mass-action-type propensities `λ` on its state
space `ℰ₀` (Assumption 2.1, assumed throughout Section 4 of the source), in which no conservation
relation couples bounded with unbounded species (Assumption 3.1). Let `Df` be an admissible set of
free species, let the restricted copy numbers be `φ(x_f) = F₀ + F₁ x_f` with natural `F₀` and
`F₁`, and suppose that the reduced network `Ñ` (bounded and free species, propensities
`λ̃_k(x_b, x_f) = λ_k(x_b, x_f, φ(x_f))`) has mass-action-type propensities on `ℰ_b × ℕ^{Df}` and
that its state space is `ℰ_b × ℕ^{Df}`. Consider the birth-cascade tree of `Ñ` over `ℰ_b`.

* *(A)* Let `(C, A)` be a minimal leaf that is death-exhaustive, with every free species in `A`
  singularly degradable with respect to `A`. Then `C × ℕ^A × {0}` (bounded part in `C`, free
  species outside `A` absent) is an irreducible state space of `Ñ`. If moreover every free species
  outside `A` is singularly degradable with respect to `A`, it is the only irreducible state space
  of `Ñ` that meets `C × ℕ^{Df}`.
* *(B)* Suppose every leaf is minimal and every leaf `(C, A)` is death-exhaustive with every free
  species singularly degradable with respect to `A`. Then the irreducible state spaces of `Ñ` are
  exactly the sets `C × ℕ^A × {0}` for the leaves `(C, A)`.

The source writes these sets as `C × ℕ^{|A|} × {0}` after relabeling the free species so that
those in `A` come first ("up to the relabeling of free species"); here no relabeling is needed.
Proposition 4.2 (stated in `mem_stateSpace_iff_and_reducedNetwork`) turns them into the
irreducible state spaces of `N`.

The hypotheses `_hlam`, `_hmix`, `_hDf` and `_hφ` are the source's standing assumptions
(Assumption 2.1 for `N` throughout Section 4, and Assumption 3.1 in Theorem 4.4) and the setting
that makes `Ñ` the source's reduced network; the conclusion concerns only `Ñ` and uses only `hred`
and `hspace`. -/
theorem_wanted irreducibleStateSpace_leafStates (N : ReactionNetwork S ρ)
    (lam : ρ → (S → ℕ) → ℝ) (x₀ : S → ℕ) (_hlam : IsMassActionType N lam (stateSpace N x₀))
    (_hmix : NoMixedConservation N) (Df : Finset S) (_hDf : IsFreeSpeciesSet N Df)
    (F₀ : RestrictedSpecies N Df → ℕ) (F₁ : RestrictedSpecies N Df → FreeSpecies Df → ℕ)
    (_hφ : IsRestrictedSpeciesMap N x₀ Df fun xf r => (F₀ r : ℝ) + ∑ f, (F₁ r f : ℝ) * xf f)
    (hred : IsMassActionType (reducedNetwork N Df) (reducedPropensity lam F₀ F₁)
      (productStates (boundedStateSet N x₀)))
    (hspace : stateSpace (reducedNetwork N Df) (reducedInit x₀) =
      productStates (boundedStateSet N x₀)) :
    (∀ p : Set (BoundedSpecies N → ℕ) × Finset (FreeSpecies Df),
      IsMinimalCascadeLeaf (reducedNetwork N Df) (boundedStateSet N x₀) Set.univ p →
      IsDeathExhaustive (reducedNetwork N Df) p →
      (∀ i ∈ p.2, IsSingularlyDegradable (reducedNetwork N Df) p.2 i) →
      IsIrreducibleStateSpace (reducedNetwork N Df) (reducedPropensity lam F₀ F₁)
          (productStates (boundedStateSet N x₀)) (leafStates p.1 p.2) ∧
        ((∀ i ∉ p.2, IsSingularlyDegradable (reducedNetwork N Df) p.2 i) →
          ∀ E, IsIrreducibleStateSpace (reducedNetwork N Df) (reducedPropensity lam F₀ F₁)
              (productStates (boundedStateSet N x₀)) E →
            (E ∩ productStates p.1).Nonempty → E = leafStates p.1 p.2)) ∧
    ((∀ p, IsCascadeLeaf (reducedNetwork N Df) (boundedStateSet N x₀) Set.univ p →
        IsMinimalCascadeLeaf (reducedNetwork N Df) (boundedStateSet N x₀) Set.univ p) →
      (∀ p, IsCascadeLeaf (reducedNetwork N Df) (boundedStateSet N x₀) Set.univ p →
        IsDeathExhaustive (reducedNetwork N Df) p ∧
          ∀ i, IsSingularlyDegradable (reducedNetwork N Df) p.2 i) →
      ∀ E, IsIrreducibleStateSpace (reducedNetwork N Df) (reducedPropensity lam F₀ F₁)
          (productStates (boundedStateSet N x₀)) E ↔
        ∃ p, IsCascadeLeaf (reducedNetwork N Df) (boundedStateSet N x₀) Set.univ p ∧
          E = leafStates p.1 p.2)

end WantedExt.Biology.Biophysics.IrreducibleStateSpacesWanted
