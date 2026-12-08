/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LemkeHowson.LabelledEndpoints
import Mathlib.Tactic

open MathlibExt.GameTheory.LemkeHowson Finset SimpleGraph

/-- A segment: two vertices, joined by an edge, labelled `{0}` and `{1}`. -/
private def segPriv : LabeledGraph (Fin 2) (Fin 2) 1 where
  graph := ⊤
  label := fun v => {v}
  card_label := fun v => card_singleton v
  label_injective := fun _ _ h => singleton_injective h
  encard_neighborSet := fun v => by
    rw [Nat.cast_one, Set.encard_eq_one]
    fin_cases v
    · exact ⟨1, by ext w; fin_cases w <;> simp⟩
    · exact ⟨0, by ext w; fin_cases w <;> simp⟩
  existsUnique_pivot := fun v k hk => by
    rw [mem_singleton] at hk
    subst hk
    fin_cases k
    · refine ⟨1, ⟨by simp, by decide⟩, fun w hw => ?_⟩
      fin_cases w
      · simp at hw
      · rfl
    · refine ⟨0, ⟨by simp, by decide⟩, fun w hw => ?_⟩
      fin_cases w
      · rfl
      · simp at hw

/-- Independent two-segment pair with reversed artificial pair `(1, 0)`. -/
private def pairRev : LabeledGraphPair (Fin 2) (Fin 2) (Fin 2) 1 1 where
  card_labels := rfl
  left := segPriv
  right := segPriv
  artificial := (1, 0)
  label_artificial := by decide

private theorem art_mem_rev : ((1 : Fin 2), (0 : Fin 2)) ∈ pairRev.configurations 1 :=
  LabeledGraphPair.IsCompletelyLabeled.mem_configurations
    (P := pairRev) (c := (1, 0)) pairRev.label_artificial 1

private theorem other_mem_rev : ((0 : Fin 2), (1 : Fin 2)) ∈ pairRev.configurations 1 := by
  change univ.erase 1 ⊆ ({0} ∪ {1} : Finset (Fin 2))
  decide

private theorem other_cl_rev : pairRev.IsCompletelyLabeled ((0 : Fin 2), (1 : Fin 2)) := by
  change ({0} ∪ {1} : Finset (Fin 2)) = univ
  decide

private theorem mid_mem_rev : ((0 : Fin 2), (0 : Fin 2)) ∈ pairRev.configurations 1 := by
  change univ.erase 1 ⊆ ({0} ∪ {0} : Finset (Fin 2))
  decide

private theorem mid_not_cl_rev :
    ¬ pairRev.IsCompletelyLabeled ((0 : Fin 2), (0 : Fin 2)) := by
  change ¬ ({0} ∪ {0} : Finset (Fin 2)) = univ
  decide

private theorem cl_cases_rev (p : Fin 2 × Fin 2) (h : pairRev.IsCompletelyLabeled p) :
    p = (1, 0) ∨ p = (0, 1) := by
  change ({p.1} ∪ {p.2} : Finset (Fin 2)) = univ at h
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b
  · exact absurd h (by decide)
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact absurd h (by decide)

private def artCfg : pairRev.configurations 1 := ⟨(1, 0), art_mem_rev⟩

private def otherCfg : pairRev.configurations 1 := ⟨(0, 1), other_mem_rev⟩

private theorem other_ne_art : (otherCfg : Fin 2 × Fin 2) ≠ pairRev.artificial := by
  decide

private theorem set_eq_singleton :
    {v : pairRev.configurations 1 |
      (v : Fin 2 × Fin 2) ≠ pairRev.artificial ∧
        pairRev.IsCompletelyLabeled (v : Fin 2 × Fin 2)} = {otherCfg} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨hne, hcl⟩
    have hc := cl_cases_rev (v : Fin 2 × Fin 2) hcl
    rcases hc with h | h
    · exact absurd h hne
    · apply Subtype.ext
      show (v : Fin 2 × Fin 2) = ((0 : Fin 2), (1 : Fin 2))
      exact h
  · intro h
    rw [h]
    exact ⟨other_ne_art, other_cl_rev⟩

/-- Exactly one non-artificial completely labelled configuration. -/
private theorem ncard_eq_one_rev :
    {v : pairRev.configurations 1 |
      (v : Fin 2 × Fin 2) ≠ pairRev.artificial ∧
        pairRev.IsCompletelyLabeled (v : Fin 2 × Fin 2)}.ncard = 1 := by
  rw [set_eq_singleton, Set.ncard_singleton]

/-- The odd parity theorem on this finite graph and missing label. -/
private example :
    Odd {v : pairRev.configurations 1 |
      (v : Fin 2 × Fin 2) ≠ pairRev.artificial ∧
        pairRev.IsCompletelyLabeled (v : Fin 2 × Fin 2)}.ncard :=
  pairRev.odd_ncard_completelyLabeled_diff_artificial 1

/-- The reachable endpoint is the concrete non-artificial endpoint `(0, 1)`. -/
private theorem reachable_is_other :
    ∃ z : pairRev.configurations 1,
      z ≠ artCfg ∧ (pairRev.configGraph 1).Reachable artCfg z ∧
        (z : Fin 2 × Fin 2) = (0, 1) := by
  obtain ⟨z, hne, hreach, hcl⟩ :=
    pairRev.exists_ne_reachable_completelyLabeled 1 artCfg rfl
  have hc := cl_cases_rev (z : Fin 2 × Fin 2) hcl
  rcases hc with h | h
  · exact absurd (Subtype.ext h) hne
  · exact ⟨z, hne, hreach, h⟩

#print axioms LabeledGraphPair.odd_ncard_completelyLabeled_diff_artificial
#print axioms LabeledGraphPair.exists_ne_reachable_completelyLabeled
