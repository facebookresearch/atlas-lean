/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Genomics.TargetAssociatedKSet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

/-!
# Checks for the target-associated k-set objective

Three genes on four samples distinguish targets earned on first hits from penalties paid on
repeated hits. The comparison changes direction when a positive penalty is smaller than the
negative of the overlapped target.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Genomics.TargetAssociatedKSet

open Finset Cslib.Algorithms.Lean.MaxNTimesCoverage

private def alterations (g : Fin 3) : Finset (Fin 4) :=
  if g = 0 then {0, 1} else if g = 1 then {1, 2} else {2, 3}

private noncomputable def target (j : Fin 4) : ℝ :=
  if j = 0 then 4 else if j = 1 then -1 else if j = 2 then 3 else 2

private noncomputable def penalty (j : Fin 4) : ℝ := if j = 1 then 2 else 1

private noncomputable abbrev score (v : Fin 4 → ℝ) := targetWeight alterations v penalty

private def allGenes : Finset (Fin 3) := {0, 1, 2}

private theorem admissible (j : Fin 4) : 0 < penalty j ∧ -target j ≤ penalty j := by
  fin_cases j <;> norm_num [target, penalty]

private theorem coverage_and_counts : coveredSamples alterations allGenes = {0, 1, 2, 3} ∧
    coverageCount alterations allGenes 0 = 1 ∧ coverageCount alterations allGenes 1 = 2 ∧
    coverageCount alterations allGenes 2 = 2 ∧ coverageCount alterations allGenes 3 = 1 := by
  decide

private theorem score_all : targetWeight alterations target penalty allGenes = 5 := by
  obtain ⟨hU, h₀, h₁, h₂, h₃⟩ := coverage_and_counts
  rw [targetWeight, hU]
  norm_num [sum_insert, h₀, h₁, h₂, h₃, target, penalty]

private theorem gain_from_zero (v : Fin 4 → ℝ) :
    score v (insert 1 {0}) - score v {0} = v 2 - penalty 1 := by
  rw [targetWeight_insert_sub _ _ _ (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))),
    show alterations 1 \ coveredSamples alterations {0} = {2} by decide,
    show alterations 1 ∩ coveredSamples alterations {0} = {1} by decide]
  simp

private theorem first_gain (v : Fin 4 → ℝ) : score v (insert 1 ∅) - score v ∅ = v 1 + v 2 := by
  simp [alterations]

private theorem gain_values : score target (insert 1 {0}) - score target {0} = 1 ∧
    score target (insert 1 ∅) - score target ∅ = 2 := by
  rw [gain_from_zero, first_gain]
  norm_num [target, penalty]

private theorem strictly_diminishing : IsSubmodular (score target) ∧
    score target (insert 1 {0}) - score target {0} <
      score target (insert 1 ∅) - score target ∅ := by
  refine ⟨targetWeight_isSubmodular _ _ _ (fun j => (admissible j).2), ?_⟩
  rw [gain_values.1, gain_values.2]
  norm_num

private theorem dendrix_all : targetWeight alterations (fun _ => 1) (fun _ => 1) allGenes = 2 := by
  rw [targetWeight_unit, coverage_and_counts.1]
  norm_num [allGenes, alterations, sum_insert]

private theorem disjoint_end_genes : score target {0, 2} = 8 := by
  have hd : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint alterations := by
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp_all [alterations, disjoint_left]
  rw [score, targetWeight_of_pairwiseDisjoint _ _ _ hd]
  norm_num [alterations, target, sum_insert]

private theorem score_two : score target {2} = 5 := by
  norm_num [score, alterations, target, sum_insert]

private theorem score_one_two : score target {1, 2} = 3 := by
  have h := targetWeight_insert_sub_eq_reset alterations target penalty
    (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))
  change score target {1, 2} - score target {2} = _ at h
  rw [score_two] at h
  norm_num [alterations, target, penalty, coveredSamples, sum_insert] at h
  exact (sub_eq_iff_eq_add.mp h).trans (by norm_num)

private theorem two_pick_run : GreedyRun alterations target penalty 2 ∅ {0, 2} := by
  apply GreedyRun.pick (g := 2) (by decide)
  · norm_num [alterations, target, sum_insert]
  · intro x _
    fin_cases x <;> norm_num [alterations, target, sum_insert]
  · rw [insert_empty]
    apply GreedyRun.pick (g := 0) (by decide)
    · change score target {2} < score target {0, 2}
      rw [score_two, disjoint_end_genes]
      norm_num
    · intro x hx
      fin_cases x
      · exact le_rfl
      · change score target {1, 2} ≤ score target {0, 2}
        rw [score_one_two, disjoint_end_genes]
        norm_num
      · exact (hx (mem_singleton_self _)).elim
    · exact .done _

private theorem first_pick_eq_two {g : Fin 3} (best : score target {2} ≤ score target {g}) :
    g = 2 := by
  fin_cases g <;> norm_num [score, alterations, target, sum_insert] at *

private theorem must_continue {R : Finset (Fin 3)}
    (h : GreedyRun alterations target penalty 1 {2} R) : R ≠ {2} := by
  cases h with
  | stop hstop =>
    have hle := hstop 0 (by decide)
    change score target {0, 2} ≤ score target {2} at hle
    rw [disjoint_end_genes, score_two] at hle
    norm_num at hle
  | pick hg _ _ rest =>
    cases rest
    exact fun he => hg (he ▸ mem_insert_self ..)

private theorem cannot_stop_at_two {R : Finset (Fin 3)}
    (h : GreedyRun alterations target penalty 2 ∅ R) : R ≠ {2} := by
  cases h with
  | stop _ => decide
  | pick _ _ best rest =>
    obtain rfl := first_pick_eq_two (best 2 (by decide))
    exact must_continue rest

private theorem zero_budget : IsOptimalKSet alterations target penalty 0 ∅ := by
  refine ⟨by simp, fun T hT => ?_⟩
  have h : T = ∅ := card_eq_zero.mp (Nat.le_zero.mp hT)
  simp [h]

private noncomputable def lowerTarget (j : Fin 4) : ℝ := if j = 1 then -3 else target j

private theorem penalty_positive_but_not_submodular : (∀ j, 0 < penalty j) ∧
    penalty 1 < -lowerTarget 1 ∧ ¬IsSubmodular (score lowerTarget) := by
  refine ⟨fun j => (admissible j).1, by norm_num [lowerTarget, penalty], ?_⟩
  intro h
  have hle := h ∅ {0} 1 (empty_subset _) (by decide)
  rw [gain_from_zero, first_gain] at hle
  norm_num [lowerTarget, target, penalty] at hle

end Cslib.Bioinformatics.Genomics.TargetAssociatedKSet
