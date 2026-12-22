/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Concordance
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Relation

/-!
# Injectivity and multistationarity under network transformations

A kinetic system consists of a stoichiometric matrix `N` and a kinetics `K`; its vector field is
`N K(x)`. Two kinetic systems on the same species are *dynamically equivalent* when their vector
fields agree on a common domain `Ω` containing the positive vectors. With `S` and `S#` their
stoichiometric subspaces (the column spaces of the stoichiometric matrices), the equivalence is
*S-including* if `S# ⊆ S`, *S-extending* if `S ⊆ S#` and *S-invariant* if `S = S#`; in each case
the second system is a *transform* of the first.

This module records, from Talabis and Mendoza:

* Proposition 16: injectivity and monostationarity pass from a system to an S-including transform,
  non-injectivity and multistationarity pass to an S-extending transform, and all four statements
  hold for an S-invariant transform;
* Proposition 15 (ii): a network obtained from a concordant network by a finite sequence of
  reactant-support-preserving shifts, reactant-support-preserving divisions and scalings is
  concordant, and has the same stoichiometric subspace (Table 5). For a network with finitely
  many species and distinct reactions with distinct endpoints, the theorem of Shinar and Feinberg
  (`WantedExt.Biology.ConcordanceWanted.isConcordant_iff_forall_isInjective`) then makes every
  weakly monotonic kinetics injective; that theorem is not restated here.

The page's sentence on which network operations are S-invariant, S-extending or S-including is
background and is not formalized: the source's Table 5 classifies shifting, dividing, merging,
scaling and splitting via rate-constant difference as S-invariant, splitting via reaction vectors
and adding dummy reactions as S-extending, and merging via reaction vectors as S-including.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", Journal of Mathematical Biology 89 (2024), 62,
https://doi.org/10.1007/s00285-024-02152-2 (preprint arXiv:2308.12586, numbering in v2):
Definitions 2, 11, 15, 17, 18, 20, 21, 23 and 24, Proposition 15, Proposition 16 and Tables 5
and 12.
-/

@[expose] public section

namespace WantedExt.Biology.NetworkTransformationsWanted

open scoped NNReal Matrix

/-- A kinetic system on the species `Species`: a finite type of reactions, a real matrix `N`
(rows are species, columns are reactions) and a real-valued function `K` of every real vector
giving the rate of every reaction; its vector field is `N K(x)`. Nothing ties `N` to complexes
or restricts `K`: for a reaction network the column of a reaction is its reaction vector
`y' - y`, and the source's kinetics are nonnegative functions on a domain `Ω ⊆ ℝ^S_{≥0}`
containing the positive vectors, positive where every reactant species is present.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Appendix A and Definition 21. -/
structure KineticSystem (Species : Type*) where
  /-- The reactions. -/
  Reaction : Type
  [instFintype : Fintype Reaction]
  /-- The stoichiometric matrix `N`. -/
  stoichiometry : Matrix Species Reaction ℝ
  /-- The kinetics `K`: the reaction rates at a concentration vector. -/
  kinetics : (Species → ℝ) → Reaction → ℝ

attribute [instance] KineticSystem.instFintype

namespace KineticSystem

variable {Species : Type*}

/-- The vector field `N K(x)` of a kinetic system.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definition 23. -/
def field (X : KineticSystem Species) (x : Species → ℝ) : Species → ℝ :=
  X.stoichiometry *ᵥ X.kinetics x

/-- The stoichiometric subspace `S`: the column space of the stoichiometric matrix.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Appendix A. -/
def stoichiometricSubspace (X : KineticSystem Species) : Submodule ℝ (Species → ℝ) :=
  LinearMap.range (Matrix.mulVecLin X.stoichiometry)

/-- `X` and `Y` are dynamically equivalent on the domain `Ω`: `N K x = N# K# x` for all `x ∈ Ω`.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definition 24. -/
def DynamicallyEquivalent (X Y : KineticSystem Species) (Ω : Set (Species → ℝ)) : Prop :=
  ∀ x ∈ Ω, X.field x = Y.field x

/-- The kinetic system is injective on the domain `Ω`: for any two distinct stoichiometrically
compatible nonnegative vectors in `Ω`, at least one of which is positive, the vector fields
differ. Stoichiometric compatibility of `x` and `y` means `y - x ∈ S`; a positive vector has every
coordinate positive.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definition 18, from G. Shinar and M. Feinberg, "Concordant chemical reaction
networks", Math. Biosci. 240 (2012), 92–113, Definition 4.3. -/
def IsInjective (X : KineticSystem Species) (Ω : Set (Species → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ y s) → x ≠ y →
    y - x ∈ X.stoichiometricSubspace → ((∀ s, 0 < x s) ∨ (∀ s, 0 < y s)) →
    X.field y ≠ X.field x

/-- The kinetic system is multistationary: some positive stoichiometric compatibility class
contains two distinct positive equilibria, that is, there are positive vectors `x ≠ y` with
`y - x ∈ S` and `N K x = N K y = 0`. It is monostationary otherwise. The kinetics is fixed: the
source's Table 12 asks for some positive rate constants; for a fixed kinetic system, as in
Proposition 16, that is this definition.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definition 23 and Table 12. -/
def IsMultistationary (X : KineticSystem Species) : Prop :=
  ∃ x y : Species → ℝ, (∀ s, 0 < x s) ∧ (∀ s, 0 < y s) ∧ x ≠ y ∧
    y - x ∈ X.stoichiometricSubspace ∧ X.field x = 0 ∧ X.field y = 0

end KineticSystem

open KineticSystem

/-- **Injectivity and multistationarity under network transformations.** Let `X` and `Y` be
kinetic systems on the same species, dynamically equivalent on a common domain `Ω` containing the
positive vectors.
1. If `S(Y) ⊆ S(X)` (`Y` is an S-including transform of `X`), injectivity of `X` on `Ω` implies
   injectivity of `Y` on `Ω`, and monostationarity of `X` implies monostationarity of `Y`.
2. If `S(X) ⊆ S(Y)` (`Y` is an S-extending transform of `X`), non-injectivity of `X` on `Ω`
   implies non-injectivity of `Y` on `Ω`, and multistationarity of `X` implies multistationarity
   of `Y`.
3. If `S(X) = S(Y)` (`Y` is an S-invariant transform of `X`), injectivity on `Ω` and
   multistationarity each hold for `X` if and only if they hold for `Y`; this is the conjunction
   of all the implications of the two parts above.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definition 15 and Proposition 16. -/
theorem_wanted injectivity_multistationarity_transfer {Species : Type*}
    (X Y : KineticSystem Species) (Ω : Set (Species → ℝ))
    (hΩ : ∀ x : Species → ℝ, (∀ s, 0 < x s) → x ∈ Ω) (h : X.DynamicallyEquivalent Y Ω) :
    (Y.stoichiometricSubspace ≤ X.stoichiometricSubspace →
      (X.IsInjective Ω → Y.IsInjective Ω) ∧ (¬ X.IsMultistationary → ¬ Y.IsMultistationary)) ∧
    (X.stoichiometricSubspace ≤ Y.stoichiometricSubspace →
      (¬ X.IsInjective Ω → ¬ Y.IsInjective Ω) ∧ (X.IsMultistationary → Y.IsMultistationary)) ∧
    (X.stoichiometricSubspace = Y.stoichiometricSubspace →
      (X.IsInjective Ω ↔ Y.IsInjective Ω) ∧ (X.IsMultistationary ↔ Y.IsMultistationary))

/-- A reaction network on the species `Species`: a finite type of reactions, each with a
reactant complex `source` and a product complex `product`, nonnegative real vectors (the
source's complexes are nonnegative linear combinations of species). Reactions are indexed, so
two reactions may have the same complexes and a reaction may have equal source and product; the
source's networks have unique reactions.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Appendix A. -/
structure ReactionNetwork (Species : Type*) where
  /-- The reactions. -/
  Reaction : Type
  [instFintype : Fintype Reaction]
  /-- The reactant complex `y` of each reaction `y → y'`. -/
  source : Reaction → Species → ℝ≥0
  /-- The product complex `y'` of each reaction `y → y'`. -/
  product : Reaction → Species → ℝ≥0

attribute [instance] ReactionNetwork.instFintype

namespace ReactionNetwork

variable {Species : Type*}

/-- The stoichiometric subspace of the network: the span of its reaction vectors `y' - y`.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Appendix A. -/
def stoichiometricSubspace (N : ReactionNetwork Species) : Submodule ℝ (Species → ℝ) :=
  WantedExt.Biology.ConcordanceWanted.stoichiometricSubspace N.source N.product

/-- The network is concordant. Talabis–Mendoza's Definition 17 (ii) prints
`sgn σ_A = sgn σ_A'`; the condition used here is Shinar–Feinberg's opposite-sign condition.

Sources:
- G. Shinar and M. Feinberg, "Concordant chemical reaction networks", Math. Biosci. 240 (2012),
  92–113, https://doi.org/10.1016/j.mbs.2012.05.004; numbering in arXiv:1109.2923,
  Definition 4.1.
- D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical systems",
  J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
  arXiv:2308.12586v2, Definition 17. -/
def IsConcordant (N : ReactionNetwork Species) : Prop :=
  WantedExt.Biology.ConcordanceWanted.IsConcordant N.source N.product

end ReactionNetwork

/-- The reaction `y₂ → y₂'` is the reaction `y → y'` shifted by the integer vector `z`
(`y₂ = y + z` and `y₂' = y' + z`), and the shift is reactant support preserving (rsp):
`supp y₂ = supp y`.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definitions 2 and 20. -/
def IsRspShift {Species : Type*} (y y' y₂ y₂' : Species → ℝ≥0) (z : Species → ℤ) : Prop :=
  (∀ s, (y₂ s : ℝ) = y s + z s) ∧ (∀ s, (y₂' s : ℝ) = y' s + z s) ∧
    Function.support y₂ = Function.support y

/-- One step from the network `N` to the network `N'` by one of the three operations of
Talabis–Mendoza's Proposition 15:
* an rsp shift of one reaction `y → y'` to `y + z → y' + z` (`z` an integer vector);
* an rsp division of one reaction `y → y'` into the two reactions `y + a → y' + a` and
  `y + b → y' + b` with both shifts rsp (`a`, `b` integer vectors);
* the scaling of one reaction `y → y'` to `m y → m y'` for a positive real number `m`.
Every other reaction is unchanged, and the reactions of `N'` are matched with those of `N` by an
equivalence.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Definitions 2, 11 and 20 and Proposition 15. The source's Definition 11 does
not restrict `m`, and the proof of its Proposition 15 scales by an arbitrary positive `λ`. -/
inductive RspStep {Species : Type*} :
    ReactionNetwork Species → ReactionNetwork Species → Prop
  | shift {N N' : ReactionNetwork Species} (e : N'.Reaction ≃ N.Reaction) (q : N.Reaction)
      (z : Species → ℤ)
      (hother : ∀ r, r ≠ q →
        N'.source (e.symm r) = N.source r ∧ N'.product (e.symm r) = N.product r)
      (hq : IsRspShift (N.source q) (N.product q) (N'.source (e.symm q))
        (N'.product (e.symm q)) z) : RspStep N N'
  | scale {N N' : ReactionNetwork Species} (e : N'.Reaction ≃ N.Reaction) (q : N.Reaction)
      (m : ℝ≥0) (hm : 0 < m)
      (hother : ∀ r, r ≠ q →
        N'.source (e.symm r) = N.source r ∧ N'.product (e.symm r) = N.product r)
      (hq : N'.source (e.symm q) = m • N.source q ∧ N'.product (e.symm q) = m • N.product q) :
      RspStep N N'
  | divide {N N' : ReactionNetwork Species} (e : N'.Reaction ≃ N.Reaction ⊕ Unit)
      (q : N.Reaction) (a b : Species → ℤ)
      (hother : ∀ r, r ≠ q →
        N'.source (e.symm (Sum.inl r)) = N.source r ∧
          N'.product (e.symm (Sum.inl r)) = N.product r)
      (ha : IsRspShift (N.source q) (N.product q) (N'.source (e.symm (Sum.inl q)))
        (N'.product (e.symm (Sum.inl q))) a)
      (hb : IsRspShift (N.source q) (N.product q) (N'.source (e.symm (Sum.inr ())))
        (N'.product (e.symm (Sum.inr ()))) b) : RspStep N N'

/-- **Reactant-support-preserving shifts, divisions and scalings keep the stoichiometric
subspace and preserve concordance.** If a reaction network `N'` is obtained from a network `N`
by a finite sequence of rsp shifts, rsp divisions and scalings by positive reals, then `N'` has
the same stoichiometric subspace as `N`, and if `N` is concordant then so is `N'`.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", J. Math. Biol. 89 (2024), 62, https://doi.org/10.1007/s00285-024-02152-2; numbering in
arXiv:2308.12586v2, Proposition 15 (ii) and Table 5 (shifting, dividing and scaling leave the
stoichiometric subspace invariant). -/
theorem_wanted concordance_preserved_by_rspTransformations {Species : Type*}
    {N N' : ReactionNetwork Species} (h : Relation.ReflTransGen RspStep N N') :
    N'.stoichiometricSubspace = N.stoichiometricSubspace ∧ (N.IsConcordant → N'.IsConcordant)

end WantedExt.Biology.NetworkTransformationsWanted
