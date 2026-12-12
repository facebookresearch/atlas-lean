/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Congruences.WordQuotientVarieties
import Batteries.Tactic.Lint

/-!
# Word domains and syntactic presentations

The empty alphabet separates the two domains, and substitution may erase letters only in the
monoid case. A syntactic quotient of a regular language recognizes its restriction in either
word domain and with either choice of order.
-/

open Cslib.Language Cslib.Language.Varieties
open scoped Computability

example : Nonempty (Word true Empty) := ⟨⟨[], by simp⟩⟩

example : IsEmpty (Word false Empty) := by
  constructor
  rintro ⟨_ | ⟨a, _⟩, h⟩
  · cases h rfl
  · exact a.elim

example : (subst (s := true) (fun _ : Unit ↦ (⟨[], by simp⟩ : Word true Unit))
    (letter ())).val = [] := rfl

example (f : Unit → Word false Unit) : (subst f (letter ())).val ≠ [] := by
  intro h
  cases (subst f (letter ())).property h

example (s b : Bool) {A : Type} [Finite A] (L : Language A) [Finite (SyntacticMonoid L)]
    (P : Set (WordQuotient s b)) (hP : ProductDivisionClosed P) :
    {w : Word s A | w.val ∈ L} ∈ languages P A ↔ syntacticPresentation s b L ∈ P :=
  mem_languages_iff_syntactic hP _ _ (isSyntactic_syntacticPresentation s b L)

#print axioms quotientVarietyEquiv
#print axioms isSyntactic_syntacticPresentation
#lint only unusedArguments in CSLibExt.Computability.Languages.Congruences.WordQuotientVarieties
