/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Nominal.OrbitFinite
public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Logic.Relation

/-!
# Atomic Kripke models

Hereditary finite support and the defining predicates for atomic Kripke models,
orbit-finiteness, and determinism over equality or ordered rational atoms.
-/

@[expose] public section

namespace Cslib.Logic.AtomicKripkeWanted

universe u v w

/-- Equality atoms are a copy of the naturals with all permutations; ordered atoms are a
copy of the rationals with all order automorphisms. The displayed equivalences transport
the action on atoms, and the order in the second case is transported from `ℚ`. -/
def AtomSymmetries (G : Type u) (A : Type v) [Group G] [MulAction G A] : Prop :=
  (∃ (_ : A ≃ ℕ) (ρ : G ≃* Equiv.Perm A), ∀ g a, g • a = ρ g a) ∨
  (∃ (e : A ≃ ℚ) (ρ : G ≃* (ℚ ≃o ℚ)), ∀ g a, e (g • a) = ρ g (e a))

/-- A well-founded extensional universe of atoms and sets, with the induced action on
membership. It may be a transitive fragment of the universe containing the sets of interest;
no finite-support restriction is imposed on its objects in advance. -/
structure AtomUniverse (G : Type u) (A : Type v) (U : Type w)
    [Group G] [MulAction G A] [MulAction G U] where
  symmetries : AtomSymmetries G A
  atom : A → U
  atom_injective : Function.Injective atom
  members : U → Set U
  atom_members : ∀ a, members (atom a) = ∅
  set_ext : ∀ x y, x ∉ Set.range atom → y ∉ Set.range atom →
    members x = members y → x = y
  membership_wellFounded : WellFounded (fun x y => x ∈ members y)
  smul_atom : ∀ (g : G) (a : A), g • atom a = atom (g • a)
  smul_members : ∀ (g : G) (x y : U), g • x ∈ members (g • y) ↔ x ∈ members y

/-- An object and every descendant along membership have finite atom support. Reflexive
transitive closure includes the object itself, its elements, and their elements at every depth.
This is hereditary finite support, as in Klin and Łełyk, Section 3.1. -/
def HereditarilySupported {G : Type u} {A : Type v} {U : Type w}
    [Group G] [MulAction G A] [MulAction G U] (V : AtomUniverse G A U) (x : U) : Prop :=
  ∀ y, Relation.ReflTransGen (fun a b => a ∈ V.members b) y x →
    ∃ S : Finset A, MulAction.Supports G (S : Set A) y

/-- The defining predicates for atomic Kripke models and their orbit-finite and deterministic
refinements. `K` and `P` are set objects; the ambient Kripke carrier is `U`, while actual states
and basic propositions are their members. Supported relations between hereditarily supported
objects are themselves hereditarily supported sets of ordered pairs. -/
structure AtomicKripkeDefinitions {G : Type u} {A : Type v} {U : Type w}
    [Group G] [MulAction G A] [MulAction G U] (V : AtomUniverse G A U) where
  isAtomic : Cslib.Modal.KripkeModel U U → U → U → Prop
  isOrbitFinite : Cslib.Modal.KripkeModel U U → U → U → Prop
  isDeterministic : Cslib.Modal.KripkeModel U U → U → U → Prop
  atomic_iff : ∀ M K P, isAtomic M K P ↔
    K ∉ Set.range V.atom ∧ P ∉ Set.range V.atom ∧
    HereditarilySupported V K ∧ HereditarilySupported V P ∧
    MulAction.Supports G (∅ : Set A) P ∧
    (∀ x y, M.rel x y → x ∈ V.members K ∧ y ∈ V.members K) ∧
    (∀ x p, M.valuation x p → x ∈ V.members K ∧ p ∈ V.members P) ∧
    (∃ S : Finset A, Cslib.Nominal.SupportsRelation G S M.rel) ∧
    (∃ S : Finset A, Cslib.Nominal.SupportsRelation G S M.valuation)
  orbitFinite_iff : ∀ M K P, isOrbitFinite M K P ↔
    isAtomic M K P ∧ Cslib.Nominal.OrbitFinite G A (V.members K)
  deterministic_iff : ∀ M K P, isDeterministic M K P ↔
    isAtomic M K P ∧ ∀ x ∈ V.members K, ∃! y, y ∈ V.members K ∧ M.rel x y

/-- **Atomic Kripke models.** For equality atoms or ordered rational atoms and their full
automorphism group, an atomic model has a hereditarily finitely supported state set `K`, an
equivariant hereditarily finitely supported set `P` of basic propositions, and finitely supported
transition and labelling relations contained in `K × K` and `K × P`. It is orbit-finite exactly
when `K` is a finite union of orbits under the pointwise stabilizer of some finite support, and
deterministic exactly when each state has one and only one successor.

The existing `Cslib.Modal.KripkeModel` supplies transitions and labels on a nonempty ambient
carrier. The actual state set may be empty and need not be equivariant. The supplied universe
records membership so hereditary support is required at every depth, rather than only for
individual states. No finiteness of the number of states is assumed.

Source: B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", Logical Methods
in Computer Science 15(4), 2019, paper 5, https://doi.org/10.23638/LMCS-15(4:5)2019;
https://arxiv.org/abs/1803.06752v3, Sections 2 and 3.1 and Definition 4.4. -/
public def_wanted atomicKripkeDefinitions {G : Type u} {A : Type v} {U : Type w}
    [Group G] [MulAction G A] [MulAction G U] (V : AtomUniverse G A U) :
    AtomicKripkeDefinitions V

end Cslib.Logic.AtomicKripkeWanted
