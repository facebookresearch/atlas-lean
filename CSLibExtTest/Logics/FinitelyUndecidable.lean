/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FinitelyUndecidable

namespace FirstOrder.Language.FinitelyUndecidableTests

open Theory

variable (L : Language)

private def tautology : L.Sentence := (⊥ : L.Sentence).not

-- The empty set of axioms entails a tautology that is not one of its axioms.
example : tautology L ∈ consequences (∅ : L.Theory) ∧
    tautology L ∉ (∅ : L.Theory) := by
  refine ⟨models_sentence_iff.mpr ?_, Set.notMem_empty _⟩
  intro M
  exact (Sentence.realize_not (M := M)).mpr (Sentence.not_realize_bot M)

-- The alternative finite presentation need not consist of axioms of the original theory.
example : ({tautology L} : L.Theory).consequences = consequences (∅ : L.Theory) := by
  refine Set.Subset.antisymm ?_ (consequences_mono (Set.empty_subset _))
  intro φ hφ
  refine models_of_models_theory (fun ψ hψ => ?_) hφ
  have heq : ψ = tautology L := Set.mem_singleton_iff.mp hψ
  subst ψ
  apply models_sentence_iff.mpr
  intro M
  exact (Sentence.realize_not (M := M)).mpr (Sentence.not_realize_bot M)

-- The uniformly true consequence predicate of a contradiction is computable.
private def contradiction : L.Theory := {⊥}

private theorem contradiction_not_satisfiable : ¬ (contradiction L).IsSatisfiable := by
  rintro ⟨M⟩
  have hbot : M ⊨ (⊥ : L.Sentence) :=
    realize_sentence_of_mem (contradiction L) (Set.mem_singleton (⊥ : L.Sentence))
  exact (Sentence.not_realize_bot M) hbot

variable (alphabet : FiniteAlphabet L)

example : (contradiction L).DecidableConsequences alphabet :=
  decidableConsequences_of_not_isSatisfiable (contradiction_not_satisfiable L)

example : ¬ (contradiction L).FinitelyUndecidable alphabet :=
  fun h => contradiction_not_satisfiable L h.isSatisfiable

-- A contradictory finite fragment rules the property out even in an otherwise arbitrary theory.
example (T : L.Theory) (hbot : (⊥ : L.Sentence) ∈ T) :
    ¬ T.FinitelyUndecidable alphabet := by
  intro h
  have hsub : contradiction L ⊆ T := Set.singleton_subset_iff.mpr hbot
  exact contradiction_not_satisfiable L (h.of_subset hsub).isSatisfiable

-- If the empty theory is decidable, no theory in that same language has the property.
example (T : L.Theory) (h₀ : DecidableConsequences (∅ : L.Theory) alphabet) :
    ¬ T.FinitelyUndecidable alphabet := by
  intro hT
  have hempty : IsFinitelyAxiomatizable (∅ : L.Theory) := by
    exact ⟨∅, by rw [Finset.coe_empty]⟩
  exact hT ∅ (Set.empty_subset _) hempty h₀

-- Finite undecidability of a structure uses its own complete theory, not the empty theory.
example (M : Type) [L.Structure M] [Nonempty M] :
    L.StructureFinitelyUndecidable alphabet M ↔
      (L.completeTheory M).FinitelyUndecidable alphabet := Iff.rfl

-- The fixed syntax numbering distinguishes a false sentence from its negation.
example : alphabet.codeSentence ⊥ ≠ alphabet.codeSentence (tautology L) := by
  intro h
  have heq := alphabet.codeSentence_injective h
  change (BoundedFormula.falsum : L.Sentence) =
    .imp .falsum .falsum at heq
  cases heq

example : alphabet.decodeSentence (alphabet.codeSentence (tautology L)) = some (tautology L) :=
  alphabet.decodeSentence_codeSentence _

example : alphabet.decodeSentence 0 = none := alphabet.decodeSentence_zero

-- Numeric negation works even when the input contains a quantifier and a bound variable.
example :
    let t : L.Term (Empty ⊕ Fin 1) := .var (.inr 0)
    let φ : L.Sentence := .all (.equal t t)
    alphabet.negateCode (alphabet.codeSentence φ) = alphabet.codeSentence φ.not :=
  alphabet.negateCode_codeSentence _

-- Consequence code membership is not membership in the set of written-down axioms.
example : alphabet.codeSentence (tautology L) ∈ consequenceCodes (∅ : L.Theory) alphabet := by
  refine (codeSentence_mem_consequenceCodes (alphabet := alphabet) (tautology L)).mpr ?_
  exact models_sentence_iff.mpr fun M =>
    (Sentence.realize_not (M := M)).mpr (Sentence.not_realize_bot M)

-- The empty theory has a nonempty model, so it does not entail falsity.
example : (⊥ : L.Sentence) ∉ consequences (∅ : L.Theory) := by
  intro h
  obtain ⟨M⟩ := Theory.isSatisfiable_empty L
  exact Sentence.not_realize_bot M (models_sentence_iff.mp h M)

-- The infinite set of logical validities has a finite axiomatization: the empty one.
example : IsFinitelyAxiomatizable (consequences (∅ : L.Theory)) := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty]
  refine Set.Subset.antisymm (consequences_mono (Set.empty_subset _)) ?_
  intro ψ hψ
  exact models_of_models_theory (fun χ hχ => hχ) hψ

-- Discharging a contradictory premise yields a validity, not the original false conclusion.
example : (∅ : L.Theory) ⊨ᵇ withPremises [⊥] ⊥ := by
  apply (models_premises_iff [⊥] ⊥).mp
  exact models_sentence_of_mem (by exact List.mem_cons_self ..)

example : ¬((∅ : L.Theory) ⊨ᵇ withPremises [] ⊥) := by
  intro h
  obtain ⟨M⟩ := Theory.isSatisfiable_empty L
  exact Sentence.not_realize_bot M (models_sentence_iff.mp h M)

-- A nonempty premise list is assembled using the ordinary indexed sentence grammar.
example : alphabet.withPremiseCodes [tautology L, ⊥] (alphabet.codeSentence ⊥) =
    alphabet.codeSentence ((tautology L).imp ((⊥ : L.Sentence).imp ⊥)) :=
  alphabet.withPremiseCodes_codeSentence _ _

-- The recognizers require no assumed oracle for logical validity or for the sentence grammar.
example : REPred (· ∈ consequenceCodes (∅ : L.Theory) alphabet) :=
  re_logicalValidityCodes alphabet

example : REPred (· ∈ consequenceCodes ({φ | φ ∈ [tautology L, ⊥]} : L.Theory) alphabet) :=
  re_consequenceCodes_of_list alphabet _

example : 0 ∉ consequenceCodes (∅ : L.Theory) alphabet := by
  rintro ⟨φ, _, h⟩
  exact alphabet.codeSentence_ne_zero φ h

example : alphabet.codeSentence (⊥ : L.Sentence) ∉ consequenceCodes (∅ : L.Theory) alphabet := by
  intro h
  have hbot := (codeSentence_mem_consequenceCodes (alphabet := alphabet) _).mp h
  obtain ⟨M⟩ := Theory.isSatisfiable_empty L
  exact Sentence.not_realize_bot M (models_sentence_iff.mp hbot M)

example (T : L.Theory) (h : T.FinitelyUndecidable alphabet) (hc : T.IsComplete) :
    ¬ T.IsFinitelyAxiomatizable := h.not_isFinitelyAxiomatizable_of_complete hc

end FirstOrder.Language.FinitelyUndecidableTests
