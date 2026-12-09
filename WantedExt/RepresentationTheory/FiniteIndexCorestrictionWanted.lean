/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

@[expose] public section

universe u

open CategoryTheory

namespace groupCohomology

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- For a finite-index subgroup `H` of `G`, corestriction in every degree is inverse Shapiro
followed by the cohomology map induced by the counit of `Rep.coindResAdjunction k H`.
The counit sends `x` to `∑ σ, σ • x(σ⁻¹)`, over left-coset representatives. Corestriction is
`k`-linear and natural in the representation, and is the norm on invariants in degree zero.

The decidability instance is required by Mathlib's finite-index adjunction; classically it is
available for every subgroup. The coset sums allow any choice of left-coset representatives.

Sources: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.29,
p. 70; J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition 2.3 (2020), Chapter I, §5, 4. Corestriction, p. 47, and §6, the map `ν` and the left-hand
diagram of Proposition (1.6.5), p. 63. -/
public theorem_wanted cor_spec {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) :
    (∀ (σ : G ⧸ H → G), (∀ q, (σ q : G ⧸ H) = q) →
      ∀ x : Rep.coind H.subtype (Rep.res H.subtype A),
        ((Rep.coindResAdjunction k H).counit.app A).hom x =
          ∑ q : G ⧸ H, A.ρ (σ q) (x.1 (σ q)⁻¹)) ∧
    (∀ n : ℕ, cor H A n =
      (coindIso (Rep.res H.subtype A) n).inv ≫
        map (MonoidHom.id G) ((Rep.coindResAdjunction k H).counit.app A) n) ∧
    (∀ (n : ℕ) (r : k) (x y : groupCohomology (Rep.res H.subtype A) n),
      cor H A n (r • x + y) = r • cor H A n x + cor H A n y) ∧
    (∀ (A' : Rep.{u} k G) (f : A ⟶ A') (n : ℕ),
      map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map f) n ≫ cor H A' n =
        cor H A n ≫ map (MonoidHom.id G) f n) ∧
    (∀ (σ : G ⧸ H → G), (∀ q, (σ q : G ⧸ H) = q) →
      ∀ a : (Rep.res H.subtype A).ρ.invariants,
        ((H0Iso A).hom (cor H A 0 ((H0Iso (Rep.res H.subtype A)).inv a)) : A) =
          ∑ q : G ⧸ H, A.ρ (σ q) (a : A))

end groupCohomology
