/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Topology.Sets.Opens
public import WantedExt.Logic.IntuitionisticNaturalDeductionWanted

@[expose] public section

namespace WantedExt.Logic.HeytingAlgebraSemanticsWanted

open Cslib.Logic.PL

universe u v

structure Semantics (Atom : Type u) where
  eval : (H : Type v) → [HeytingAlgebra H] → (Atom → H) → Proposition Atom → H
  satisfies : (H : Type v) → [HeytingAlgebra H] → (Atom → H) → Proposition Atom → Prop
  entails : Set (Proposition Atom) → Proposition Atom → Prop

/-- Heyting algebra semantics of intuitionistic propositional logic: valuations extend arbitrary
assignments of atoms by interpreting falsum as bottom, conjunction as infimum, disjunction as
supremum and implication as Heyting implication. Satisfaction means evaluation to top, and semantic
consequence preserves satisfaction for every Heyting algebra and assignment. The atom type is
arbitrary, and the universe of algebras is fixed but arbitrary. Mathlib's `HeytingAlgebra` supplies
the bounded lattice, the adjunction `c ≤ a ⇨ b ↔ c ⊓ a ≤ b`, and pseudocomplement `aᶜ = a ⇨ ⊥`;
its distributive lattice structure follows from the adjunction. For every topological space, its
open sets carry a Heyting algebra structure whose implication is the interior of the union of
the first set's complement and the second set. Here the complement is taken in the ambient space.

Source: M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
lecture notes (1998), published by Elsevier (2006), Studies in Logic and the Foundations of
Mathematics 149, §2.4, Definitions 2.4.1 and 2.4.4, Proposition 2.4.3 and Notation 2.4.5. -/
public def_wanted heytingAlgebraSemantics (Atom : Type u) :
    { s : Semantics.{u, v} Atom //
      (∀ (H : Type v) [HeytingAlgebra H] (assignment : Atom → H),
        (∀ a : Atom, s.eval H assignment (.atom a) = assignment a) ∧
        s.eval H assignment .falsum = ⊥ ∧
        (∀ A B : Proposition Atom,
          s.eval H assignment (.and A B) = s.eval H assignment A ⊓ s.eval H assignment B) ∧
        (∀ A B : Proposition Atom,
          s.eval H assignment (.or A B) = s.eval H assignment A ⊔ s.eval H assignment B) ∧
        (∀ A B : Proposition Atom,
          s.eval H assignment (.imp A B) = s.eval H assignment A ⇨ s.eval H assignment B) ∧
        (∀ A : Proposition Atom, s.satisfies H assignment A ↔ s.eval H assignment A = ⊤)) ∧
      (∀ (Γ : Set (Proposition Atom)) (A : Proposition Atom),
        s.entails Γ A ↔
          ∀ (H : Type v) [HeytingAlgebra H] (assignment : Atom → H),
            (∀ B ∈ Γ, s.satisfies H assignment B) → s.satisfies H assignment A) ∧
      (∀ (X : Type v) [TopologicalSpace X] (a b : TopologicalSpace.Opens X),
        ((a ⇨ b : TopologicalSpace.Opens X) : Set X) = interior ((a : Set X)ᶜ ∪ b)) }

end WantedExt.Logic.HeytingAlgebraSemanticsWanted
