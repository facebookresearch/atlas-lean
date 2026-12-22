/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation

/-! # Explicit encoding of arbitrary finite word-labelled transducers

Source: Berstel, *Transductions and Context-Free Languages*, electronic edition,
<http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>, III.6.
-/

@[expose] public section

namespace Cslib.Automata.WordTransducer

variable {Q A B : Type*} [Finite Q] [Finite A] [Finite B]

/-- Present a word-labelled transducer by listing its labelled edges.
Repeated copies of an edge do not affect membership. Either word of the
label can be empty.

Derived here as an explicit-data constructor for the pinned model.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, Eq. (6.1). -/
def ofEdgeList (s : Q) (final : Set Q) (edges : List (Q × (FreeMonoid A × FreeMonoid B) × Q)) :
    WordTransducer Q A B where
  automaton := {
    toNA := {
      toLTS := ⟨fun p l q => (p, l, q) ∈ edges⟩
      start := {s} }
    accept := final }
  unique_start := ⟨s, rfl, fun _ h => h⟩
  finite_edges := edges.finite_toSet

/-- The natural-number packet for a finite transducer: numbers of states,
input symbols and output symbols; one initial state; final-state list;
and a list of source, input word, output word, target quadruples.

Derived here as an encoding of the complete finite input of the decision problem.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, Eq. (6.1), and IV.1. -/
abbrev Code := ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × List ℕ × List ℕ × ℕ)

/-- Decode a packet with checked state and symbol indices. Empty input
labels, empty output labels, and an empty set of final states are legal.
A malformed index rejects the whole packet.

Derived here to fix the input language for computable functionality.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, Eq. (6.1), and IV.1. -/
def decode : Code → Option (Σ q a b : ℕ, WordTransducer (Fin q) (Fin a) (Fin b))
  | (q, a, b, s, finals, rawEdges) => do
    let ofBound (n i : ℕ) : Option (Fin n) := if h : i < n then some ⟨i, h⟩ else none
    let start ← ofBound q s
    let fs ← finals.mapM (ofBound q)
    let edges ← rawEdges.mapM fun (p, x, y, r) => do
      let src ← ofBound q p
      let x' ← x.mapM (ofBound a)
      let y' ← y.mapM (ofBound b)
      let dst ← ofBound q r
      pure (src, (FreeMonoid.ofList x', FreeMonoid.ofList y'), dst)
    pure ⟨q, a, b, ofEdgeList start {r | r ∈ fs} edges⟩

/-- The decision language of valid finite transducer packets that assign at
most one output to every input, including the empty input. Invalid packets
are outside the language. This definition does not supply a decider.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6 and IV.1, functionality decision problem. -/
def FunctionalCode (c : Code) : Prop :=
  ∃ d, decode c = some d ∧ ∀ w, (d.2.2.2.realized w).Subsingleton

end Cslib.Automata.WordTransducer
