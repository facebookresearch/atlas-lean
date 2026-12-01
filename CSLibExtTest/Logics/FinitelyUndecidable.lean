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

example [Primcodable L.Sentence] : (contradiction L).DecidableConsequences :=
  decidableConsequences_of_not_isSatisfiable (contradiction_not_satisfiable L)

example [Primcodable L.Sentence] : ¬ (contradiction L).FinitelyUndecidable :=
  fun h => contradiction_not_satisfiable L h.isSatisfiable

-- A contradictory finite fragment rules the property out even in an otherwise arbitrary theory.
example [Primcodable L.Sentence] (T : L.Theory) (hbot : (⊥ : L.Sentence) ∈ T) :
    ¬ T.FinitelyUndecidable := by
  intro h
  have hsub : contradiction L ⊆ T := Set.singleton_subset_iff.mpr hbot
  exact contradiction_not_satisfiable L (h.of_subset hsub).isSatisfiable

-- If the empty theory is decidable, no theory in that same language has the property.
example [Primcodable L.Sentence] (T : L.Theory) (h₀ : DecidableConsequences (∅ : L.Theory)) :
    ¬ T.FinitelyUndecidable := by
  intro hT
  have hempty : IsFinitelyAxiomatizable (∅ : L.Theory) := by
    exact ⟨∅, by rw [Finset.coe_empty]⟩
  exact hT ∅ (Set.empty_subset _) hempty h₀

-- Finite undecidability of a structure uses its own complete theory, not the empty theory.
example (M : Type) [L.Structure M] [Nonempty M] [Primcodable L.Sentence] :
    L.StructureFinitelyUndecidable M ↔ (L.completeTheory M).FinitelyUndecidable := Iff.rfl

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

end FirstOrder.Language.FinitelyUndecidableTests
