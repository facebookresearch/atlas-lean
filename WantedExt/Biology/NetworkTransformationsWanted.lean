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
fields agree on a common domain `Ω ⊇ ℝᵐ_{>0}`. With `S` and `S#` their stoichiometric subspaces
(the column spaces of the stoichiometric matrices), the equivalence is *S-including* if
`S# ⊆ S`, *S-extending* if `S ⊆ S#` and *S-invariant* if `S = S#`; in each case the second system
is a *transform* of the first.

This module records, from Talabis and Mendoza:

* Proposition 16: injectivity and monostationarity pass from a system to an S-including transform,
  non-injectivity and multistationarity pass to an S-extending transform, and all four statements
  hold for an S-invariant transform;
* Propositions 12 and 15 in the form needed for concordance: a network obtained from a
  concordant network by a finite sequence of reactant-support-preserving shifts,
  reactant-support-preserving divisions and scalings is concordant (and has the same
  stoichiometric subspace). Combined with the theorem of Shinar and Feinberg
  (`WantedExt.Biology.ConcordanceWanted.isConcordant_iff_forall_isInjective`), every weakly
  monotonic kinetics on such a network is then injective.

Source: D. A. Talabis and E. Mendoza, "Network transformation-based analysis of biochemical
systems", Journal of Mathematical Biology 89 (2024), 62,
https://doi.org/10.1007/s00285-024-02152-2 (preprint arXiv:2308.12586): Definitions 2, 15 and 20,
Propositions 14–16 and Definition 18 of the injectivity of a kinetic system.
-/

@[expose] public section

namespace WantedExt.Biology.NetworkTransformationsWanted

open scoped NNReal Matrix

/-- A kinetic system on the species `Species`: a finite set of reactions, a stoichiometric
matrix `N` (rows are species, columns are reactions; its column of a reaction is the reaction
vector `y' - y`) and a kinetics `K` giving the rate of every reaction at every concentration
vector. -/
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

/-- The vector field `N K(x)` of a kinetic system. -/
def field (X : KineticSystem Species) (x : Species → ℝ) : Species → ℝ :=
  X.stoichiometry *ᵥ X.kinetics x

/-- The stoichiometric subspace `S`: the column space of the stoichiometric matrix. -/
def stoichiometricSubspace (X : KineticSystem Species) : Submodule ℝ (Species → ℝ) :=
  LinearMap.range (Matrix.mulVecLin X.stoichiometry)

/-- `X` and `Y` are dynamically equivalent on the domain `Ω`: `N K x = N# K# x` for all `x ∈ Ω`. -/
def DynamicallyEquivalent (X Y : KineticSystem Species) (Ω : Set (Species → ℝ)) : Prop :=
  ∀ x ∈ Ω, X.field x = Y.field x

/-- The kinetic system is injective on the domain `Ω` (Talabis–Mendoza, Definition 18, from
Shinar–Feinberg): for any two distinct stoichiometrically compatible nonnegative vectors in `Ω`,
at least one of which is positive, the vector fields differ. Stoichiometric compatibility of `x`
and `y` means `y - x ∈ S`; a positive vector has every coordinate positive. -/
def IsInjective (X : KineticSystem Species) (Ω : Set (Species → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ y s) → x ≠ y →
    y - x ∈ X.stoichiometricSubspace → ((∀ s, 0 < x s) ∨ (∀ s, 0 < y s)) →
    X.field y ≠ X.field x

/-- The kinetic system is multistationary: some positive stoichiometric compatibility class
contains two distinct positive equilibria, that is, there are positive vectors `x ≠ y` with
`y - x ∈ S` and `N K x = N K y = 0`. It is monostationary otherwise. -/
def IsMultistationary (X : KineticSystem Species) : Prop :=
  ∃ x y : Species → ℝ, (∀ s, 0 < x s) ∧ (∀ s, 0 < y s) ∧ x ≠ y ∧
    y - x ∈ X.stoichiometricSubspace ∧ X.field x = 0 ∧ X.field y = 0

end KineticSystem

open KineticSystem

/-- **Injectivity and multistationarity under network transformations** (Talabis–Mendoza,
Proposition 16). Let `X` and `Y` be kinetic systems on the same species, dynamically equivalent
on a common domain `Ω` containing the positive vectors.
1. If `S(Y) ⊆ S(X)` (`Y` is an S-including transform of `X`), injectivity of `X` implies
   injectivity of `Y`, and monostationarity of `X` implies monostationarity of `Y`.
2. If `S(X) ⊆ S(Y)` (`Y` is an S-extending transform of `X`), non-injectivity of `X` implies
   non-injectivity of `Y`, and multistationarity of `X` implies multistationarity of `Y`.
3. If `S(X) = S(Y)` (`Y` is an S-invariant transform of `X`), injectivity and multistationarity
   each hold for `X` if and only if they hold for `Y`; this is the conjunction of all the
   implications of the two parts above. -/
theorem_wanted injectivity_multistationarity_transfer {Species : Type*}
    (X Y : KineticSystem Species) (Ω : Set (Species → ℝ))
    (hΩ : ∀ x : Species → ℝ, (∀ s, 0 < x s) → x ∈ Ω) (h : X.DynamicallyEquivalent Y Ω) :
    (Y.stoichiometricSubspace ≤ X.stoichiometricSubspace →
      (X.IsInjective Ω → Y.IsInjective Ω) ∧ (¬ X.IsMultistationary → ¬ Y.IsMultistationary)) ∧
    (X.stoichiometricSubspace ≤ Y.stoichiometricSubspace →
      (¬ X.IsInjective Ω → ¬ Y.IsInjective Ω) ∧ (X.IsMultistationary → Y.IsMultistationary)) ∧
    (X.stoichiometricSubspace = Y.stoichiometricSubspace →
      (X.IsInjective Ω ↔ Y.IsInjective Ω) ∧ (X.IsMultistationary ↔ Y.IsMultistationary))

/-- A reaction network on the species `Species`: a finite set of reactions, each with a
reactant complex `source` and a product complex `product` (nonnegative real vectors; the source
works with integer combinations of species). -/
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

/-- The stoichiometric subspace of the network: the span of its reaction vectors `y' - y`. -/
def stoichiometricSubspace (N : ReactionNetwork Species) : Submodule ℝ (Species → ℝ) :=
  WantedExt.Biology.ConcordanceWanted.stoichiometricSubspace N.source N.product

/-- The network is concordant (Shinar–Feinberg, Definition 4.1; Talabis–Mendoza, Definition 17). -/
def IsConcordant (N : ReactionNetwork Species) : Prop :=
  WantedExt.Biology.ConcordanceWanted.IsConcordant N.source N.product

end ReactionNetwork

/-- The complex `y₂` is `y` shifted by the integer vector `z` and its support is that of `y`:
`y₂ = y + z` and `supp y₂ = supp y`. A shift of a reaction `y → y'` to `y + z → y' + z` is
*reactant support preserving* (rsp) when `supp (y + z) = supp y`
(Talabis–Mendoza, Definition 20). -/
def IsRspShift {Species : Type*} (y y' y₂ y₂' : Species → ℝ≥0) (z : Species → ℤ) : Prop :=
  (∀ s, (y₂ s : ℝ) = y s + z s) ∧ (∀ s, (y₂' s : ℝ) = y' s + z s) ∧
    Function.support y₂ = Function.support y

/-- One step from the network `N` to the network `N'` by one of the operations of
Talabis–Mendoza's Definitions 2, 11 and 20 that carry no restriction on the kinetics:
* an rsp shift of one reaction `y → y'` to `y + z → y' + z` (`z` an integer vector);
* an rsp division of one reaction `y → y'` into the two reactions `y + a → y' + a` and
  `y + b → y' + b` with both shifts rsp (`a`, `b` integer vectors);
* the scaling of one reaction `y → y'` to `m y → m y'` for a positive real number `m`. The
  source's Definition 11 does not restrict `m`, and the proof of its Proposition 15 scales by an
  arbitrary positive `λ`; every positive real `m` is covered here.
Every other reaction is unchanged, and the reactions of `N'` are matched with those of `N` by an
equivalence. -/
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
subspace and preserve concordance** (Talabis–Mendoza, Proposition 15, with the stoichiometric
invariance of the operations from their Table 5). If a reaction network `N'` is obtained from a
network `N` by a finite sequence of rsp shifts, rsp divisions and scalings, then it has the same
stoichiometric subspace as `N`, and if `N` is concordant then so is `N'`. By the theorem of
Shinar and Feinberg
(`WantedExt.Biology.ConcordanceWanted.isConcordant_iff_forall_isInjective`), every weakly
monotonic kinetics on a concordant network is injective; the source's proof of its Proposition 15
goes through this characterization, and the statement here is the concordance claim itself. -/
theorem_wanted concordance_preserved_by_rspTransformations {Species : Type*}
    {N N' : ReactionNetwork Species} (h : Relation.ReflTransGen RspStep N N') :
    N'.stoichiometricSubspace = N.stoichiometricSubspace ∧ (N.IsConcordant → N'.IsConcordant)

end WantedExt.Biology.NetworkTransformationsWanted
