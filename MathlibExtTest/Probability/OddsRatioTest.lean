/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.OddsRatio

/-! # Tests for binary odds ratios -/

open ProbabilityTheory
open scoped BigOperators ENNReal

private noncomputable def selection : Fin 2 → Fin 2 → ℝ :=
  ![![1 / 5, 2 / 5], ![2 / 5, 3 / 5]]

private theorem selection_pos (i j : Fin 2) : 0 < selection i j := by
  fin_cases i <;> fin_cases j <;> norm_num [selection]

private theorem oddsRatio_selection : oddsRatio selection = 3 / 4 := by
  norm_num [oddsRatio, selection]

example : oddsRatio selection = 3 / 4 ∧ oddsRatio selection < 1 := by
  rw [oddsRatio_selection]
  norm_num

example (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    oddsRatio (normalizedCells (fun i j => w i j * selection i j)) <
      oddsRatio (normalizedCells w) := by
  rw [oddsRatio_normalizedCells _ (fun i j => mul_pos (hw i j) (selection_pos i j)),
    oddsRatio_normalizedCells _ hw, oddsRatio_mul, oddsRatio_selection]
  exact mul_lt_of_lt_one_right (oddsRatio_pos w hw) (by norm_num)

example : (∑ i, ∑ j, normalizedCells selection i j) = 1 :=
  (normalizedCells_distribution selection selection_pos).2

example : oddsRatio (fun i j => selection i j / (-2)) = 3 / 4 :=
  (oddsRatio_normalize selection (-2) (by norm_num)).trans oddsRatio_selection

example : oddsRatio (fun i j => (-2) * selection i j * (3 : ℝ)) = 3 / 4 :=
  (oddsRatio_row_col_scale selection (fun _ => -2) (fun _ => 3)
    (fun _ => by norm_num) (fun _ => by norm_num)).trans oddsRatio_selection

example : oddsRatio (fun i j => selection j i) = 3 / 4 :=
  (oddsRatio_transpose selection).trans oddsRatio_selection

example : oddsRatio (fun i j => selection i j.rev) = 4 / 3 := by
  rw [oddsRatio_swap_exposure, oddsRatio_selection]
  norm_num

private noncomputable def weights : Fin 2 → Fin 2 → ℝ :=
  ![![1 / 8, 1 / 4], ![1 / 4, 3 / 8]]

private noncomputable def binaryPmf : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (weights x.1 x.2)) (by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    change ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 4) +
      (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 8)) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

example : oddsRatio (fun i j => (binaryPmf (i, j)).toReal) = 3 / 4 := by
  rw [binaryPmf.oddsRatio_eq]
  simp only [binaryPmf, PMF.ofFintype_apply]
  norm_num [weights, ENNReal.toReal_ofReal]

example (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    oddsRatio (fun i j => w i j * selection i j) ≤ oddsRatio w := by
  apply selected_oddsRatio_le w selection hw
  · exact mul_pos (selection_pos 1 0) (selection_pos 0 1)
  · exact mul_le_mul_of_add_le_add_of_sub_mul_sub_nonneg
      (p00 := 1 / 5) (p01 := 2 / 5) (p10 := 2 / 5) (p11 := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num)

example (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    oddsRatio (normalizedCells (fun i j => w i j * selection i j)) ≤
      oddsRatio (normalizedCells w) := by
  apply normalized_selected_oddsRatio_le w selection hw selection_pos
  exact mul_le_mul_of_odds_le_of_sub_mul_sub_nonneg
    (p00 := 1 / 5) (p01 := 2 / 5) (p10 := 2 / 5) (p11 := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def opposite : Fin 2 → Fin 2 → ℝ :=
  ![![2 / 5, 1 / 5], ![3 / 5, 1 / 2]]

private theorem opposite_pos (i j : Fin 2) : 0 < opposite i j := by
  fin_cases i <;> fin_cases j <;> norm_num [opposite]

private theorem oddsRatio_opposite : oddsRatio opposite = 5 / 3 := by
  norm_num [oddsRatio, opposite]

example (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    oddsRatio w ≤ oddsRatio (fun i j => w i j * opposite i j) := by
  apply le_selected_oddsRatio w opposite hw
  · exact mul_pos (opposite_pos 1 0) (opposite_pos 0 1)
  · exact mul_le_mul_of_add_le_add_of_sub_mul_sub_nonpos
      (p00 := 2 / 5) (p01 := 1 / 5) (p10 := 3 / 5) (p11 := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)

example (w : Fin 2 → Fin 2 → ℝ) (hw : ∀ i j, 0 < w i j) :
    oddsRatio (normalizedCells w) ≤
      oddsRatio (normalizedCells (fun i j => w i j * opposite i j)) := by
  apply le_normalized_selected_oddsRatio w opposite hw opposite_pos
  exact mul_le_mul_of_odds_le_of_sub_mul_sub_nonpos
    (p00 := 2 / 5) (p01 := 1 / 5) (p10 := 3 / 5) (p11 := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : oddsRatio opposite = 5 / 3 ∧ oddsRatio (normalizedCells opposite) = 5 / 3 :=
  ⟨oddsRatio_opposite, (oddsRatio_normalizedCells opposite opposite_pos).trans oddsRatio_opposite⟩

-- Rows (1, 2) and (3, 4) have total 10 and odds ratio 2/3, before and after normalization.
private noncomputable def rowsTable : Fin 2 → Fin 2 → ℝ :=
  ![![1, 2], ![3, 4]]

private theorem rowsTable_pos (i j : Fin 2) : 0 < rowsTable i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rowsTable]

private theorem oddsRatio_rowsTable : oddsRatio rowsTable = 2 / 3 := by
  norm_num [oddsRatio, rowsTable]

example : oddsRatio rowsTable = 2 / 3 ∧ oddsRatio (normalizedCells rowsTable) = 2 / 3 :=
  ⟨oddsRatio_rowsTable,
    (oddsRatio_normalizedCells rowsTable rowsTable_pos).trans oddsRatio_rowsTable⟩

-- A zero denominator uses totalized real division.
example : oddsRatio ![![1, 0], ![1, 1]] = 0 := by
  norm_num [oddsRatio]

-- Standalone counterexample to dropping the sign hypothesis in the additive implication.
example : (2 / 5 : ℝ) + 2 / 5 ≤ 3 / 5 + 1 / 5 ∧
    ¬ ((2 / 5 : ℝ) * (2 / 5) ≤ (3 / 5) * (1 / 5)) := by
  norm_num
