/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.EilenbergCorrespondence

/-!
# Tests for Eilenberg's variety theorem

The reverse implication gives the variety of languages with finite aperiodic syntactic
monoids. A singleton language belongs to this variety, whereas the even-length language
over `Bool` does not: consecutive powers of a letter alternate acceptance. The forward
implication gives a pseudovariety that contains the singleton's syntactic monoid and
excludes the even-length language's syntactic monoid.

Source: Eilenberg, "Automata, Languages, and Machines" Vol. B (1976), Chapter IV, Theorem 3.1.
-/

namespace CSLibExtTest.TheoryOfComputation.EilenbergCorrespondence

open scoped Computability
open Cslib.Language Cslib.Language.EilenbergCorrespondenceWanted

private theorem aperiodic_variety :
    IsVariety (fun {α : Type} [Finite α] (L : Language α) ↦
      ∃ _ : Finite (SyntacticMonoid L), IsAperiodic (SyntacticMonoid L)) := by
  apply eilenberg_correspondence.mpr
  refine ⟨fun (M : Type) [Monoid M] [Finite M] ↦ IsAperiodic M,
    aperiodic_isPseudovariety, ?_, ?_⟩
  · intro α _ L ⟨hfinite, _⟩
    let _ := hfinite
    exact isRegular_of_finite_syntacticMonoid L
  · intro α _ L _
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

private theorem singleton_member :
    ∃ _ : Finite (SyntacticMonoid ({[true]} : Language Bool)),
      IsAperiodic (SyntacticMonoid ({[true]} : Language Bool)) := by
  exact ⟨finite_syntacticMonoid_of_isRegular (IsStarFree.singleton true).isRegular,
    (IsStarFree.singleton true).aperiodic_syntacticMonoid⟩

private def parityDFA : DFA Bool Bool where
  step q _ := !q
  start := false
  accept := {false}

private def evenLanguage : Language Bool := parityDFA.accepts

private theorem even_regular : evenLanguage.IsRegular := by
  exact Language.isRegular_iff.mpr ⟨Bool, inferInstance, parityDFA, rfl⟩

example : [true, false] ∈ evenLanguage ∧ [true] ∉ evenLanguage := by
  change false = false ∧ true ≠ false
  decide

example : [true] ∈ evenLanguageᶜ ∧ [true, false] ∉ evenLanguageᶜ := by
  change true ≠ false ∧ ¬ (false ≠ false)
  decide

private theorem even_pow_succ (n : ℕ) :
    FreeMonoid.toList (FreeMonoid.of true ^ (n + 1)) ∈ evenLanguage ↔
      FreeMonoid.toList (FreeMonoid.of true ^ n) ∉ evenLanguage := by
  rw [pow_succ, FreeMonoid.toList_mul]
  change parityDFA.eval ((FreeMonoid.of true ^ n).toList ++ [true]) = false ↔
    parityDFA.eval (FreeMonoid.of true ^ n).toList ≠ false
  rw [DFA.eval_append_singleton]
  cases parityDFA.eval (FreeMonoid.of true ^ n).toList <;> decide

private theorem even_not_aperiodic : ¬ IsAperiodic (SyntacticMonoid evenLanguage) := by
  intro h
  obtain ⟨n, hn⟩ := h (syntacticMorphism evenLanguage (FreeMonoid.of true))
  have he := syntacticRel_pow_of_pow_eq hn 1 1
  simp only [one_mul, mul_one] at he
  by_cases hmem : FreeMonoid.toList (FreeMonoid.of true ^ n) ∈ evenLanguage
  · exact (even_pow_succ n).mp (he.mpr hmem) hmem
  · exact hmem (he.mp ((even_pow_succ n).mpr hmem))

example : ¬ (∃ _ : Finite (SyntacticMonoid evenLanguage),
    IsAperiodic (SyntacticMonoid evenLanguage)) := by
  rintro ⟨_, h⟩
  exact even_not_aperiodic h

example : ∃ P : ∀ (M : Type), [Monoid M] → [Finite M] → Prop,
    IsPseudovariety P ∧
      ∃ (_ : Finite (SyntacticMonoid ({[true]} : Language Bool)))
        (_ : Finite (SyntacticMonoid evenLanguage)),
        P (SyntacticMonoid ({[true]} : Language Bool)) ∧
          ¬ P (SyntacticMonoid evenLanguage) := by
  obtain ⟨hfinite, hsingleton⟩ := singleton_member
  let _ := hfinite
  let _ := finite_syntacticMonoid_of_isRegular even_regular
  obtain ⟨P, hP, _, hiff⟩ := eilenberg_correspondence.mp aperiodic_variety
  refine ⟨P, hP, inferInstance, inferInstance, hiff.mp ⟨inferInstance, hsingleton⟩, ?_⟩
  intro h
  exact even_not_aperiodic (hiff.mpr h).2

end CSLibExtTest.TheoryOfComputation.EilenbergCorrespondence
