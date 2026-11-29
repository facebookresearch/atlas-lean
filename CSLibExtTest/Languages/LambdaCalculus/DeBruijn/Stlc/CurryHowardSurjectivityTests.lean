/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.CurryHowardSurjectivity

/-!
# Tests for Curry-Howard surjectivity

Positive examples recover hand-built derivations of `a → a` and of modus ponens as translations
of terms, and check that the closed terms `λx. λy. x` and `λx. λy. y` at a base type are
different terms with the same translation. Negative examples show that the hypotheses of the
surjectivity results are needed: a derivation by conjunction introduction is not in the
implicational fragment; a derivation by an axiom of the theory is neither in the fragment nor
the translation of any term, although terms of its type in its context exist; and no list
context has a conjunction among its hypotheses.
-/

open scoped CslibStlc
open Cslib.Logic Cslib.Logic.LegacyPL InferenceSystem

namespace Cslib.Languages.LambdaCalculus.Stlc

namespace CurryHowardSurjectivityTests

/-- A base type. -/
abbrev a : Ty Nat := .base 0

/-- A second base type, distinct from `a`. -/
abbrev b : Ty Nat := .base 1

/-- The derivation of `a → a` in minimal logic: assume `a`, then discharge it. -/
def idDeriv : (Theory.MPL Nat).Derivation ∅ (a ⇒ a).toProp :=
  .implI ∅ (.ass (Finset.mem_insert_self _ _))

/-- The derivation of `a → a` is in the implicational fragment. -/
theorem idDeriv_isImplicational : IsImplicational idDeriv := by
  exact .implI _ (.atom 0) (.ass _ (.atom 0))

/-- The derivation of `a → a` is the translation of a closed term. -/
theorem idDeriv_image :
    ∃ t : Tm [] (a ⇒ a), HEq (t.toDerivation (T := Theory.MPL Nat)) idDeriv := by
  exact Tm.toDerivation_surjective idDeriv idDeriv_isImplicational rfl rfl

/-- Modus ponens from the hypotheses `a → b` and `a`, by implication elimination. -/
def mpDeriv : (Theory.MPL Nat).Derivation (ctxHyps [a ⇒ b, a]) b.toProp :=
  .implE (A := a.toProp) (.ass (by decide)) (.ass (by decide))

/-- Modus ponens is the translation of a term in the context `[a ⇒ b, a]`. -/
theorem mpDeriv_image :
    ∃ t : Tm [a ⇒ b, a] b, HEq (t.toDerivation (T := Theory.MPL Nat)) mpDeriv := by
  have h : IsImplicational mpDeriv :=
    .implE _ _ (.ass _ (.imp (.atom 0) (.atom 1))) (.ass _ (.atom 0))
  exact Tm.toDerivation_surjective mpDeriv h rfl rfl

/-- At the base type `a`, the closed terms `λx. λy. x` and `λx. λy. y` are different. -/
theorem kTm_ne_kStarTm_base : kTm a ≠ kStarTm a := by
  exact kTm_ne_kStarTm a

/-- At the base type `a`, the closed terms `λx. λy. x` and `λx. λy. y` have the same translation
in minimal logic. -/
theorem toDerivation_kTm_eq_kStarTm_base :
    (kTm a).toDerivation (T := Theory.MPL Nat) = (kStarTm a).toDerivation := by
  exact Tm.toDerivation_kTm_eq_kStarTm a

/-- A derivation of `a ∧ a` from the hypothesis `a`, by conjunction introduction. -/
def andDeriv : (Theory.MPL Nat).Derivation {a.toProp} (.and a.toProp a.toProp) :=
  .andI (.ass (Finset.mem_singleton_self _)) (.ass (Finset.mem_singleton_self _))

/-- Conjunction introduction is outside the implicational fragment. -/
theorem andDeriv_not_isImplicational : ¬ IsImplicational andDeriv := by
  intro h
  cases h

/-- The theory whose only axiom is the atom `0`. -/
def atomTheory : Theory Nat := {Proposition.atom 0}

/-- A derivation of `a` from the hypothesis `a` that uses the axiom of `atomTheory` instead of
the hypothesis. -/
def axDeriv : atomTheory.Derivation (ctxHyps [a]) a.toProp := .ax (Set.mem_singleton _)

/-- A derivation by an axiom of the theory is outside the implicational fragment. -/
theorem axDeriv_not_isImplicational : ¬ IsImplicational axDeriv := by
  intro h
  cases h

/-- The context `[a]` has a term of type `a`, its variable, so the next statement quantifies
over a nonempty type. -/
example : Tm [a] a := .var .zero

/-- A derivation by an axiom of the theory is the translation of no term of its type in its
context. -/
theorem axDeriv_not_mem_image :
    ∀ t : Tm [a] a, ¬ HEq (t.toDerivation (T := atomTheory)) axDeriv := by
  intro t h
  have h' := eq_of_heq h
  cases t with
  | var x => cases h'
  | app f u => cases h'

/-- No list context has the hypotheses `a` and `a ∧ a`: a conjunction is the proposition of no
simple type. This is why `Tm.exists_of_isImplicational` asks for implicational hypotheses. -/
theorem no_list_context_with_conjunction :
    ¬ ∃ Δ : List (Ty Nat), ctxHyps Δ = {a.toProp, Proposition.and a.toProp a.toProp} := by
  rintro ⟨Δ, hΔ⟩
  have hmem : Proposition.and a.toProp a.toProp ∈ ctxHyps Δ := by
    rw [hΔ]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [ctxHyps, List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨C, -, hC⟩ := hmem
  cases C <;> cases hC

end CurryHowardSurjectivityTests

end Cslib.Languages.LambdaCalculus.Stlc
