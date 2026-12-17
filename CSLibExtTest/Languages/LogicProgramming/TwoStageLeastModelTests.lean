/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.TwoStageLeastModel

/-!
# Tests for the two-stage computation of the least Herbrand model

The programs `P₁ = {q ←, p ← q}` and `P₂ = {r ← p}`, whose least model `{p, q, r}` is computed
in two stages; and the programs `P₁ = {p ← r}` and `P₂ = {r ←}`, where the head `r` of `P₂` occurs
in the body of `P₁` and the two-stage computation misses `p`.
-/

namespace CSLibExtTest.Languages.LogicProgramming.TwoStageLeastModel

open Cslib.LogicProgramming

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r

open Atom

/-- The first stage `q ←`, `p ← q`. -/
private def stage₁ : Set (DefiniteClause Atom) :=
  {⟨q, []⟩, ⟨p, [q]⟩}

/-- The second stage `r ← p`. -/
private def stage₂ : Set (DefiniteClause Atom) :=
  {⟨r, [p]⟩}

/-- The least model of `q ←`, `p ← q` is `{p, q}`. -/
private theorem leastModel_stage₁ : leastModel stage₁ = {p, q} := by
  refine subset_antisymm ((leastModel_characterization _).2.1.2 ?_) fun a ha ↦ ?_
  · rintro c (rfl | rfl) _ <;> simp
  · have hq : q ∈ leastModel stage₁ :=
      (leastModel_characterization stage₁).2.1.1 ⟨q, []⟩ (by simp [stage₁]) (by simp)
    have hp : p ∈ leastModel stage₁ :=
      (leastModel_characterization stage₁).2.1.1 ⟨p, [q]⟩ (by simp [stage₁]) (by simpa using hq)
    rcases ha with rfl | rfl
    · exact hp
    · exact hq

/-- The head `r` of `r ← p` occurs in no body of `q ←`, `p ← q`. -/
private theorem stage_condition : ∀ c₂ ∈ stage₂, ∀ c₁ ∈ stage₁, c₂.head ∉ c₁.body := by
  rintro c₂ rfl c₁ (rfl | rfl) <;> simp

/-- The second stage over `{p, q}`: the least model of `r ← p` with the facts `p ←`, `q ←` is
`{p, q, r}`. -/
private theorem leastModel_stage₂ :
    leastModel (stage₂ ∪ factClauses {p, q}) = {p, q, r} := by
  refine subset_antisymm ((leastModel_characterization _).2.1.2 ?_) fun a ha ↦ ?_
  · refine isModel_union_iff.mpr ⟨?_, isModel_factClauses_iff.mpr (by simp [Set.insert_subset_iff])⟩
    rintro c rfl _
    simp
  · have hM := isModel_union_iff.mp
      (leastModel_characterization (stage₂ ∪ factClauses {p, q})).2.1.1
    have hpq := isModel_factClauses_iff.mp hM.2
    have hp : p ∈ leastModel (stage₂ ∪ factClauses {p, q}) := hpq (by simp)
    have hq : q ∈ leastModel (stage₂ ∪ factClauses {p, q}) := hpq (by simp)
    have hr : r ∈ leastModel (stage₂ ∪ factClauses {p, q}) :=
      hM.1 ⟨r, [p]⟩ rfl (by simpa using hp)
    rcases ha with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr

/-- The least model of `q ←`, `p ← q`, `r ← p` is `{p, q, r}`, computed in two stages. -/
example : leastModel (stage₁ ∪ stage₂) = {p, q, r} := by
  rw [leastModel_union_eq_twoStage stage_condition, leastModel_stage₁, leastModel_stage₂]

/-- The program `p ← r`, whose body uses the head of the second stage. -/
private def bad₁ : Set (DefiniteClause Atom) :=
  {⟨p, [r]⟩}

/-- The program `r ←`. -/
private def bad₂ : Set (DefiniteClause Atom) :=
  {⟨r, []⟩}

/-- Without the stage condition the two stages can differ: `p` lies in the least model of
`p ← r`, `r ←`, but not in the least model of `r ←` over the least model `∅` of `p ← r`. -/
example : leastModel (bad₁ ∪ bad₂) ≠ leastModel (bad₂ ∪ factClauses (leastModel bad₁)) := by
  have h₁ : leastModel bad₁ = ∅ :=
    Set.subset_empty_iff.mp ((leastModel_characterization _).2.1.2 (by rintro c rfl hb; simp at hb))
  intro h
  have hM := isModel_union_iff.mp (leastModel_characterization (bad₁ ∪ bad₂)).2.1.1
  have hr : r ∈ leastModel (bad₁ ∪ bad₂) := hM.2 ⟨r, []⟩ rfl (by simp)
  have hp : p ∈ leastModel (bad₁ ∪ bad₂) := hM.1 ⟨p, [r]⟩ rfl (by simpa using hr)
  have hsub : leastModel (bad₂ ∪ factClauses (leastModel bad₁)) ⊆ {r} := by
    rw [h₁]
    refine (leastModel_characterization _).2.1.2
      (isModel_union_iff.mpr ⟨?_, isModel_factClauses_iff.mpr (by simp)⟩)
    rintro c rfl _
    simp
  have := hsub (h ▸ hp)
  simp at this

end CSLibExtTest.Languages.LogicProgramming.TwoStageLeastModel
