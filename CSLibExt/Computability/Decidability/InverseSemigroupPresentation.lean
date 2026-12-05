/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import MathlibExt.GroupTheory.InverseSemigroupPresentation

/-!
# TM2 word problems for inverse semigroup and inverse monoid presentations

The presentation algebra lives in `MathlibExt.GroupTheory.InverseSemigroupPresentation`.
Here signed lists and first-letter and tail pairs supply inputs to the two `TM2Decidable`
predicates.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.InverseSemigroupPresentation

open MetaMathlibExt.InverseSemigroupPresentation

/-- The inverse monoid word problem on two signed lists, allowing the empty word. -/
def EncodedWordProblem {n : ℕ} (rel : Word (Fin n) → Word (Fin n) → Prop)
    (p : List (Fin n × Bool) × List (Fin n × Bool)) : Prop :=
  wordProblem rel (FreeMonoid.ofList p.1) (FreeMonoid.ofList p.2)

/-- The word problem for a finite alphabet as a TM2 decision problem on pairs of lists.
This predicate does not assert that a decider exists for every presentation. -/
def HasDecidableWordProblem {n : ℕ} (rel : Word (Fin n) → Word (Fin n) → Prop) : Prop :=
  TM2Decidable (EncodedWordProblem rel)

/-- The inverse semigroup word problem on two first-letter and tail codes. The first letter
is retained even when its tail is empty. -/
def EncodedSemigroupWordProblem {n : ℕ}
    (rel : NonemptyWord (Fin n) → NonemptyWord (Fin n) → Prop)
    (p : ((Fin n × Bool) × List (Fin n × Bool)) × ((Fin n × Bool) × List (Fin n × Bool))) : Prop :=
  semigroupWordProblem rel ⟨p.1.1, p.1.2⟩ ⟨p.2.1, p.2.2⟩

/-- The inverse semigroup word problem on a finite alphabet is decidable if a TM2 machine
can test equality on pairs of nonempty words, each encoded by its first letter and tail. -/
def HasDecidableSemigroupWordProblem {n : ℕ}
    (rel : NonemptyWord (Fin n) → NonemptyWord (Fin n) → Prop) : Prop :=
  TM2Decidable (EncodedSemigroupWordProblem rel)

end Cslib.Decidability.InverseSemigroupPresentation
