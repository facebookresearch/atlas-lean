/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Congruence.Hom

@[expose] public section

namespace MathlibExt.GroupTheory.QueueActionMonoidWanted

universe u

/-- A write is `Sum.inl`, a read is `Sum.inr`, and `none` is the absorbing error state. -/
noncomputable def queueStep (A : Type u) (q : Option (FreeMonoid A))
    (letter : A ⊕ A) : Option (FreeMonoid A) := by
  classical
  exact match q, letter with
    | none, _ => none
    | some q, Sum.inl a => some (q * FreeMonoid.of a)
    | some q, Sum.inr a =>
      match q.toList with
      | [] => none
      | b :: tail => if b = a then some (FreeMonoid.ofList tail) else none

/-- Execute an action word from left to right on a queue or the error state. -/
noncomputable def queueAction (A : Type u) (q : Option (FreeMonoid A))
    (word : FreeMonoid (A ⊕ A)) : Option (FreeMonoid A) :=
  word.toList.foldl (queueStep A) q

/-- The monoid of queue actions over a finite alphabet with at least two letters is the
quotient `c.Quotient` by equality of the induced actions on every ordinary queue content.
This declaration specifies the congruence `c` and its natural epimorphism `c.mk'`.
Writes append at the rear, reads fail unless the front letter matches, the empty action word
is the identity, and errors are absorbing, as specified by `queueStep` and `queueAction`.

Source: M. Huschenbett, D. Kuske and G. Zetzsche, "The monoid of queue actions",
Semigroup Forum 95(3):475–508 (2017), doi:10.1007/s00233-016-9835-4;
arXiv:1404.5479v1, Section 3, Definition 3.2. -/
def_wanted queueActionMonoid (A : Type u) [Fintype A] (hcard : 2 ≤ Fintype.card A) :
    { c : Con (FreeMonoid (A ⊕ A)) //
      (∀ v w : FreeMonoid (A ⊕ A),
        c v w ↔ ∀ q : FreeMonoid A, queueAction A (some q) v = queueAction A (some q) w) ∧
      Function.Surjective (c.mk' : FreeMonoid (A ⊕ A) →* c.Quotient) }

end MathlibExt.GroupTheory.QueueActionMonoidWanted
