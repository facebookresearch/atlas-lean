/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

namespace WantedExt.Biology.GluedReactionNetworksWanted

open MvPolynomial

/-- The symbolic mass-action coordinate for species `s`. Rate variables are indexed by
`Sum.inl r`, concentration variables by `Sum.inr s`, and complexes by `src` and `prod`. -/
noncomputable def massActionPolynomial {S ρ : Type*} [Fintype S] [Fintype ρ]
    (src prod : ρ → S → ℕ) (s : S) : MvPolynomial (ρ ⊕ S) ℚ :=
  ∑ r, X (Sum.inl r) * (∏ t, X (Sum.inr t) ^ src r t) *
    C ((prod r s : ℚ) - src r s)

/-- The steady-state ideal in the rational polynomial ring with symbolic rates and species. -/
noncomputable def steadyStateIdeal {S ρ : Type*} [Fintype S] [Fintype ρ]
    (src prod : ρ → S → ℕ) : Ideal (MvPolynomial (ρ ⊕ S) ℚ) :=
  Ideal.span (Set.range (massActionPolynomial src prod))

/-- Specialization to a piece: retain its reaction-rate and species variables and send all
other variables to zero. Shared reactions retain the same rate variable. -/
noncomputable def specialization {S ρ : Type*} [DecidableEq S] [DecidableEq ρ]
    (species : Finset S) (reactions : Finset ρ) :
    MvPolynomial (ρ ⊕ S) ℚ →+*
      MvPolynomial ({r // r ∈ reactions} ⊕ {s // s ∈ species}) ℚ :=
  eval₂Hom C (fun v => match v with
    | Sum.inl r => if h : r ∈ reactions then X (Sum.inl ⟨r, h⟩) else 0
    | Sum.inr s => if h : s ∈ species then X (Sum.inr ⟨s, h⟩) else 0)

/-- The elimination ideal, viewed as a set in the ambient polynomial ring: intersect the
steady-state ideal with the subring using all rates and only observable species. -/
noncomputable def eliminationInvariants {S ρ : Type*}
    (I : Ideal (MvPolynomial (ρ ⊕ S) ℚ)) (observable : Set S) :
    Set (MvPolynomial (ρ ⊕ S) ℚ) :=
  (I : Set _) ∩ (supported ℚ {v : ρ ⊕ S | match v with
    | Sum.inl _ => True
    | Sum.inr s => s ∈ observable} : Set _)

/-- **Steady-state invariants of glued reaction networks.** For finite mass-action networks
`N₁` and `N₂` whose union is `N`, specialization to either piece recovers its full steady-state
ideal and sends every observable invariant of `N` to an observable invariant of that piece.

The network is represented by its source and product complexes, indexed by reactions; the
reaction index uniquely identifies a directed pair of distinct complexes. The species of each
piece are exactly those occurring in its complexes. Gluing is either over complexes (a shared
nonzero complex and no common reaction) or over reactions (at least one common reaction).
The target observables are the ambient observable species that occur in the piece.
The finiteness and incidence conditions make explicit the source's reaction-network convention.

The elimination containment can be strict: for `X₁ ⇄ X₂`, eliminating `X₁` gives the zero
ideal for the union, whereas the piece `X₂ → X₁` retains the invariant `κ₂ x₂`.
This does not weaken the equality for the full steady-state ideals.

Source: E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction
networks", Journal of Mathematical Biology (2020), Sections 2.3 and 4, in particular
Lemma 4.3, Proposition 4.4 and Example 4.5, https://doi.org/10.1007/s00285-020-01477-y. -/
theorem_wanted specialization_steadyStateIdeal_and_eliminationInvariants
    {S ρ : Type*} [Fintype S] [Fintype ρ] [DecidableEq S] [DecidableEq ρ]
    (src prod : ρ → S → ℕ)
    (hDistinct : ∀ r, src r ≠ prod r)
    (hReactionIndex : Function.Injective (fun r => (src r, prod r)))
    (hSpecies : ∀ s, ∃ r, src r s ≠ 0 ∨ prod r s ≠ 0)
    (species : Fin 2 → Finset S) (reactions : Fin 2 → Finset ρ)
    (hUnion : reactions 0 ∪ reactions 1 = Finset.univ)
    (hPieceSpecies : ∀ i s, s ∈ species i ↔
      ∃ r ∈ reactions i, src r s ≠ 0 ∨ prod r s ≠ 0)
    (hGluing :
      (Disjoint (reactions 0) (reactions 1) ∧
        ∃ y : S → ℕ, y ≠ 0 ∧
          (∃ r ∈ reactions 0, src r = y ∨ prod r = y) ∧
          (∃ r ∈ reactions 1, src r = y ∨ prod r = y)) ∨
      (reactions 0 ∩ reactions 1).Nonempty)
    (observable : Set S) :
    ∀ i : Fin 2,
      let srcᵢ : {r // r ∈ reactions i} → {s // s ∈ species i} → ℕ :=
        fun r s => src r.val s.val
      let prodᵢ : {r // r ∈ reactions i} → {s // s ∈ species i} → ℕ :=
        fun r s => prod r.val s.val
      let φᵢ := specialization (species i) (reactions i)
      φᵢ '' (steadyStateIdeal src prod : Set _) = (steadyStateIdeal srcᵢ prodᵢ : Set _) ∧
        φᵢ '' eliminationInvariants (steadyStateIdeal src prod) observable ⊆
          eliminationInvariants (steadyStateIdeal srcᵢ prodᵢ) {s | s.val ∈ observable}

end WantedExt.Biology.GluedReactionNetworksWanted
