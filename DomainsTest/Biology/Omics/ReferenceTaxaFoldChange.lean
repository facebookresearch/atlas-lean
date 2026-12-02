/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ReferenceTaxaFoldChange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Finite profiles for reference-set recovery and the strict-majority rule -/

open Domains.Biology.Omics.ReferenceTaxaFoldChange Finset

-- Use the existing closure theorem to recover unit total for every positive profile.
private theorem relative_mass_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) : ∑ j, relAbundance A j = 1 := by
  simp only [relAbundance_eq_closureOp hA]
  exact MathlibExt.Biology.Omics.CompositionalCoherence.sum_closureOp ⟨A, hA⟩

private def baseline {n : ℕ} : Fin n → ℝ := fun _ ↦ 1
private noncomputable def oddProfile : Fin 3 → ℝ := ![1, 1, 4]

-- The last taxon quadruples in absolute abundance, but only doubles in relative abundance.
private theorem odd_changed_fold :
    absFoldChange baseline oddProfile 2 = 4 ∧ relFoldChange baseline oddProfile 2 = 2 := by
  norm_num [absFoldChange, relFoldChange, relAbundance, totalAbundance, baseline, oddProfile,
    Fin.sum_univ_succ]

private theorem baseline_pos {n : ℕ} (j : Fin n) : 0 < baseline j := zero_lt_one

private theorem odd_pos (j : Fin 3) : 0 < oddProfile j := by fin_cases j <;> norm_num [oddProfile]

-- Normalize to the combined relative mass of taxa 0 and 1, not to the whole profile.
private theorem two_reference_taxa :
    (relAbundance oddProfile 2 / ∑ k ∈ ({0, 1} : Finset (Fin 3)), relAbundance oddProfile k) /
      (relAbundance baseline (2 : Fin 3) /
        ∑ k ∈ ({0, 1} : Finset (Fin 3)), relAbundance baseline k) = 4 := by
  rw [referenceSet_recovery baseline_pos odd_pos {0, 1} (by simp) (by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num [oddProfile, baseline])]
  norm_num [oddProfile, baseline]

-- Strict ordering survives normalization; so does a tie between distinct taxa.
private theorem odd_order :
    relFoldChange baseline oddProfile 1 < relFoldChange baseline oddProfile 2 ∧
    relFoldChange baseline oddProfile 1 ≤ relFoldChange baseline oddProfile 0 := by
  rw [relFoldChange_lt_iff baseline_pos odd_pos, relFoldChange_le_iff baseline_pos odd_pos]
  norm_num [absFoldChange, oddProfile, baseline]

private noncomputable def initial : Fin 3 → ℝ := ![1, 2, 3]
private noncomputable def doubled (j : Fin 3) : ℝ := 2 * initial j

-- Every absolute abundance changes, but none of the relative abundances changes.
private theorem doubling_invisible (j : Fin 3) :
    relAbundance doubled j = relAbundance initial j := by
  fin_cases j <;> norm_num [doubled, initial, relAbundance, totalAbundance, Fin.sum_univ_succ]

private theorem doubling_converse (j : Fin 3) :
    absFoldChange initial doubled j = 2 ∧ IsDifferentiallyAbundant initial doubled j := by
  constructor
  · rw [absFoldChange_eq_total_ratio (by intro k; fin_cases k <;> norm_num [initial])
      (by intro k; fin_cases k <;> norm_num [doubled, initial]) doubling_invisible]
    norm_num [totalAbundance, doubled, initial, Fin.sum_univ_succ]
  · fin_cases j <;> norm_num [IsDifferentiallyAbundant, doubled, initial]

private theorem odd_majority : Fintype.card (Fin 3) <
    2 * (univ.filter fun j : Fin 3 ↦ oddProfile j = baseline j).card := by
  simp only [card_filter, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  norm_num [oddProfile, baseline]

-- Two out of three are unchanged. The changed taxon lies above the median.
private theorem odd_median : median (relFoldChange baseline oddProfile) = 1 / 2 := by
  rw [median_relFoldChange baseline_pos odd_pos odd_majority]
  norm_num [totalAbundance, oddProfile, baseline, Fin.sum_univ_succ]

private theorem odd_changed_off_median :
    relFoldChange baseline oddProfile 2 ≠ median (relFoldChange baseline oddProfile) := by
  exact mt (nonDA_iff_relFoldChange_eq_median baseline_pos odd_pos odd_majority 2).mpr
    (by norm_num [oddProfile, baseline])

private noncomputable def evenInitial : Fin 4 → ℝ := ![1, 3, 1, 1]
private theorem even_pos (j : Fin 4) : 0 < evenInitial j := by
  fin_cases j <;> norm_num [evenInitial]

private theorem even_majority : Fintype.card (Fin 4) <
    2 * (univ.filter fun j : Fin 4 ↦ baseline j = evenInitial j).card := by
  simp only [card_filter, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  norm_num [evenInitial, baseline]

-- Three out of four are unchanged; this time the changed taxon lies below the median.
private theorem even_median : median (relFoldChange evenInitial baseline) = 3 / 2 := by
  rw [median_relFoldChange even_pos baseline_pos even_majority]
  norm_num [totalAbundance, evenInitial, baseline, Fin.sum_univ_succ]

private theorem even_unchanged_at_median :
    relFoldChange evenInitial baseline 2 = median (relFoldChange evenInitial baseline) := by
  rw [← nonDA_iff_relFoldChange_eq_median even_pos baseline_pos even_majority]
  norm_num [evenInitial, baseline]

private noncomputable def halfChanged : Fin 4 → ℝ := ![1, 1, 3, 3]

private theorem half_changed_count :
    (univ.filter fun j : Fin 4 ↦ halfChanged j ≠ baseline j).card = 2 := by
  simp only [card_filter, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  norm_num [halfChanged, baseline]

private theorem half_folds : relFoldChange baseline halfChanged = ![1/2, 1/2, 3/2, 3/2] := by
  funext j
  fin_cases j <;> norm_num [relFoldChange, relAbundance, totalAbundance, halfChanged, baseline,
    Fin.sum_univ_succ]

-- At exactly half, the middle entries differ. Their average is one, not either fold change.
private theorem half_median : median (relFoldChange baseline halfChanged) = 1 := by
  rw [half_folds, median, Multiset.midpointMedian_eq_sorted, Fin.univ_val_map, Multiset.coe_sort]
  let xs : List ℝ := [1/2, 1/2, 3/2, 3/2]
  have hs : xs.Pairwise (· ≤ ·) := by norm_num [xs, List.pairwise_cons]
  have he : (List.ofFn (![1/2, 1/2, 3/2, 3/2] : Fin 4 → ℝ)).mergeSort
      (fun a b ↦ decide (a ≤ b)) = xs := List.mergeSort_eq_self (· ≤ ·) hs
  rw [he]
  norm_num [xs]

private theorem half_rule_fails :
    halfChanged 0 = baseline (0 : Fin 4) ∧
      relFoldChange baseline halfChanged 0 ≠ median (relFoldChange baseline halfChanged) := by
  rw [half_median, half_folds]
  norm_num [halfChanged, baseline]
