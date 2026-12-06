/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.DPLLT.TheorySolver

open FirstOrder Cslib.Algorithms.SAT.DPLLT Cslib.Logic.LegacyPL

private def topAtoms (L : Language) : Nat → L.Sentence := fun _ ↦ ⊤

private theorem top_sat_iff (L : Language) (input : Finset (Nat × Bool)) :
    (theoryWithLiterals (∅ : L.Theory) (topAtoms L) input).IsSatisfiable ↔
      ∀ lit ∈ input, lit.2 = true := by
  constructor
  · rintro ⟨N⟩ ⟨i, bit⟩ hmem
    cases bit with
    | true => rfl
    | false =>
      have hsat : N ⊨ literalSentence (topAtoms L) (i, false) :=
        Language.Theory.realize_sentence_of_mem
          (theoryWithLiterals (∅ : L.Theory) (topAtoms L) input) (Or.inr ⟨_, hmem, rfl⟩)
      change N ⊨ (⊤ : L.Sentence).not at hsat
      exact ((Language.Sentence.realize_not N).mp hsat (Language.Sentence.realize_top N)).elim
  · intro h
    obtain ⟨N⟩ := Language.Theory.isSatisfiable_empty L
    let model : N ⊨ theoryWithLiterals (∅ : L.Theory) (topAtoms L) input := ⟨by
      intro φ hφ
      rcases hφ with hempty | ⟨lit, hlit, rfl⟩
      · exact hempty.elim
      · simp [literalSentence, topAtoms, h lit hlit]⟩
    exact Language.Theory.Model.isSatisfiable N

private def topSolver : TheorySolver where
  check input := if ∀ lit ∈ input, lit.2 = true then .consistent else .conflict input
  propagate input := if (0, true) ∈ input then none else some ((0, true), ∅)

private theorem topSolver_sound (L : Language) : topSolver.Sound (∅ : L.Theory) (topAtoms L) := by
  constructor
  · intro input expl hc
    by_cases hp : ∀ lit ∈ input, lit.2 = true
    · simp only [topSolver, ite_eq_left hp] at hc
      cases hc
    · have he : input = expl := TheoryCheckResult.conflict.inj (by
        simpa only [topSolver, ite_eq_right hp] using hc)
      subst expl
      exact ⟨Finset.Subset.refl _, fun hsat ↦ hp ((top_sat_iff L input).mp hsat)⟩
  · intro input lit expl h
    by_cases hm : (0, true) ∈ input
    · simp [topSolver, hm] at h
    · have he : ((0, true), (∅ : Finset (Nat × Bool))) = (lit, expl) :=
        Option.some.inj (by simpa only [topSolver, ite_eq_right hm] using h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨hm, Finset.empty_subset _, Language.Theory.models_sentence_iff.mpr ?_⟩
      intro N
      simp [literalSentence, topAtoms]

private theorem topSolver_complete (L : Language) :
    topSolver.Complete (∅ : L.Theory) (topAtoms L) :=
  fun input hn ↦ ⟨input, by
    have hp : ¬ ∀ lit ∈ input, lit.2 = true := fun h ↦ hn ((top_sat_iff L input).mpr h)
    simp only [topSolver, ite_eq_right hp]⟩

-- Check finite answers, including propagation from the empty explanation and no repeated output.
example : topSolver.check ({(0, true)} : Finset (Nat × Bool)) = .consistent := by decide +kernel

example : topSolver.check ({(3, false)} : Finset (Nat × Bool)) = .conflict {(3, false)} := by
  decide +kernel

example : topSolver.propagate ∅ = some ((0, true), ∅) := by decide +kernel

example : topSolver.propagate {(0, true)} = none := by decide +kernel

example (L : Language) :
    (theoryWithLiterals (∅ : L.Theory) (topAtoms L) {(0, true)}).IsSatisfiable :=
  (topSolver.check_eq_consistent_iff _ _ (topSolver_sound L) (topSolver_complete L) _).mp
    (by decide +kernel)

-- Propositional consistency alone does not imply consistency modulo the theory/atom interpretation.
example (L : Language) : CNFSat ([(3, false)] :: []) ∧
    ¬ (theoryWithLiterals (∅ : L.Theory) (topAtoms L) {(3, false)}).IsSatisfiable := by
  refine ⟨cnfSat_iff_exists_satisfies.mpr ⟨fun _ ↦ false, ?_⟩, ?_⟩
  · intro clause hclause
    rcases List.mem_singleton.mp hclause with rfl
    exact ⟨(3, false), List.mem_singleton_self _, rfl⟩
  · intro hsat
    have h := (top_sat_iff L _).mp hsat (3, false) (Finset.mem_singleton_self _)
    cases h

-- An arbitrary explanation is not valid merely because the theory implies its suggested literal.
private def badExplanation : TheorySolver where
  check := topSolver.check
  propagate _ := some ((0, true), {(1, true)})

example (L : Language) : ¬ badExplanation.Sound (∅ : L.Theory) (topAtoms L) := by
  intro hs
  have hsubset := (hs.propagation (input := ∅) (lit := (0, true)) (expl := {(1, true)}) rfl).2.1
  exact Finset.notMem_empty _ (hsubset (Finset.mem_singleton_self _))

private def wrongPolarity : TheorySolver where
  check := topSolver.check
  propagate _ := some ((0, false), ∅)

-- A fresh literal with a subset explanation still has to be a consequence of that explanation.
example (L : Language) : ¬ wrongPolarity.Sound (∅ : L.Theory) (topAtoms L) := by
  intro hs
  have he := (hs.propagation (input := ∅) (lit := (0, false)) (expl := ∅) rfl).2.2
  obtain ⟨N⟩ := (top_sat_iff L ∅).mpr (by simp)
  have hr := Language.Theory.models_sentence_iff.mp he N
  change N ⊨ (⊤ : L.Sentence).not at hr
  exact (Language.Sentence.realize_not N).mp hr (Language.Sentence.realize_top N)

-- An empty input need not be consistent when the background theory is inconsistent.
example (L : Language) :
    ¬ (theoryWithLiterals ({⊥} : L.Theory) (topAtoms L) ∅).IsSatisfiable := by
  rintro ⟨N⟩
  have h : N ⊨ (⊥ : L.Sentence) :=
    Language.Theory.realize_sentence_of_mem (theoryWithLiterals {⊥} (topAtoms L) ∅)
      (Or.inl (by simp))
  exact Language.Sentence.not_realize_bot N h

-- A solver may be sound without being complete, even when it never propagates anything.
private def emptySolver : TheorySolver := ⟨fun _ ↦ .consistent, fun _ ↦ none⟩

example (L : Language) : emptySolver.Sound (∅ : L.Theory) (topAtoms L) := by
  constructor <;> intros <;> contradiction

example (L : Language) : ¬ emptySolver.Complete (∅ : L.Theory) (topAtoms L) := by
  intro hc
  have hn : ¬ (theoryWithLiterals (∅ : L.Theory) (topAtoms L) {(3, false)}).IsSatisfiable := by
    intro hsat
    have h := (top_sat_iff L _).mp hsat (3, false) (Finset.mem_singleton_self _)
    cases h
  obtain ⟨_, h⟩ := hc _ hn
  cases h
