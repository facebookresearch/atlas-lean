/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Inequality.DissimilarityIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Economics.Inequality.DissimilarityIndex

open Finset MathlibExt.Economics.Inequality
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

private noncomputable abbrev shares {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  a i / ∑ j, a j

-- Proportional counts normalize to the same shares even though the totals differ.
example :
    let p := shares ![2, 4, 0]
    let q := shares ![1, 2, 0]
    p = q ∧ tvDist p q = 0 := by
  dsimp only
  constructor
  · funext i
    fin_cases i <;> norm_num [shares, Fin.sum_univ_three]
  · norm_num [tvDist_eq_sum_abs_sub_div_two, shares, Fin.sum_univ_three,
      abs_of_nonneg, abs_of_nonpos]

-- Disjoint supports give distance one, with a vacant area in neither support.
example :
    let a : Fin 3 → ℝ := ![7, 0, 0]
    let b : Fin 3 → ℝ := ![0, 3, 0]
    (∀ i, a i = 0 ∨ b i = 0) ∧ tvDist (shares a) (shares b) = 1 := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> simp
  · norm_num [tvDist_eq_sum_abs_sub_div_two, shares, Fin.sum_univ_three,
      abs_of_nonneg, abs_of_nonpos]

private noncomputable abbrev p : Fin 4 → ℝ := shares ![2, 0, 1, 0]
private noncomputable abbrev q : Fin 4 → ℝ := shares ![1, 1, 1, 0]

-- Area 2 has equal positive shares, and area 3 is vacant. Neither is selected.
open Classical in
example : univ.filter (fun i ↦ q i < p i) = ({0} : Finset (Fin 4)) := by
  ext i
  fin_cases i <;> norm_num [p, q, shares, Fin.sum_univ_four]

-- Overlapping groups with different shares give a strictly interior index.
example : tvDist p q = 1 / 3 ∧ 0 < tvDist p q ∧ tvDist p q < 1 ∧
    p 0 ≠ q 0 ∧ 0 < p 2 ∧ 0 < q 2 := by
  norm_num [tvDist_eq_sum_abs_sub_div_two, p, q, shares, Fin.sum_univ_four,
    abs_of_nonneg, abs_of_nonpos]

open Classical in
example : IsGreatest (Set.range (fun E : Finset (Fin 4) ↦ |(∑ i ∈ E, p i) - ∑ i ∈ E, q i|))
    (1 / 3 : ℝ) := by
  refine ⟨⟨{0}, ?_⟩, ?_⟩
  · norm_num [p, q, shares, Fin.sum_univ_four, abs_of_nonneg]
  · rintro _ ⟨E, rfl⟩
    change |(∑ i ∈ E, p i) - ∑ i ∈ E, q i| ≤ _
    have hE : univ.filter (fun i ↦ i ∈ E) = E := by ext i; simp
    rw [← sum_sub_distrib, ← hE, sum_filter, Fin.sum_univ_four]
    by_cases h₀ : (0 : Fin 4) ∈ E <;> by_cases h₁ : (1 : Fin 4) ∈ E <;>
      norm_num [h₀, h₁, p, q, shares, Fin.sum_univ_four, abs_of_nonneg, abs_of_nonpos]

-- A client extracts the disjoint-support endpoint from the public theorem.
example : tvDist (shares ![7, 0, 0]) (shares ![0, 3, 0]) = 1 := by
  have h := dissimilarity_eq_totalVariation ![7, 0, 0] ![0, 3, 0]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
  apply h.2.2.2.2.2.mpr
  intro i
  fin_cases i <;> simp

end MathlibExtTest.Economics.Inequality.DissimilarityIndex
