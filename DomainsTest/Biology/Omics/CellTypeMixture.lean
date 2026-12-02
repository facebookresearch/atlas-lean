/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CellTypeMixture
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the linear mixture model for cell type fractions
-/

open Matrix Domains.Biology.Omics.CellTypeMixture

/-! A signature matrix `B₀` over three marker genes and two cell types, and the bulk profile `M₀`
of one sample made of one quarter of the first cell type and three quarters of the second. -/

local notation "B₀" => (!![1, 0; 0, 1; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)
local notation "M₀" => (!![1 / 4; 3 / 4; 1] : Matrix (Fin 3) (Fin 1) ℝ)
local notation "F₀" => (!![1 / 4; 3 / 4] : Matrix (Fin 2) (Fin 1) ℝ)

/-- Non-vacuity: `F₀` is a fractional abundance matrix for `B₀` and `M₀`, with three marker genes
for two cell types. -/
private theorem isFractionalAbundance_F₀ : IsFractionalAbundance B₀ M₀ F₀ := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro i t; fin_cases i <;> fin_cases t <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro j; fin_cases j; ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro t j; fin_cases t <;> fin_cases j <;> norm_num

/-- The column of `F₀` sums to one, so its entries lie in `[0, 1]` and the bulk profile is the
mixture `(1 / 4) • B₀.col 0 + (3 / 4) • B₀.col 1`. -/
example : (∀ t, F₀ t 0 ∈ Set.Icc (0 : ℝ) 1) ∧
    (M₀).col 0 = (1 / 4 : ℝ) • (B₀).col 0 + (3 / 4 : ℝ) • (B₀).col 1 := by
  have h := isFractionalAbundance_F₀.mem_Icc_and_col_eq_sum (j := 0)
    (by norm_num [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two] using h

/-- The normalization is needed: twice the first cell type gives a fractional abundance matrix
whose column sums to `2` and has the entry `2`, which is no proportion. -/
example : IsFractionalAbundance B₀ !![2; 0; 2] !![2; 0] ∧
    ¬ (!![2; 0] : Matrix (Fin 2) (Fin 1) ℝ) 0 0 ≤ 1 := by
  refine ⟨⟨?_, ?_, by norm_num, ?_, ?_⟩, by norm_num⟩
  · intro i t; fin_cases i <;> fin_cases t <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro j; fin_cases j; ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro t j; fin_cases t <;> fin_cases j <;> norm_num

/-- The system must be overdetermined: a square signature matrix, with as many marker genes as
cell types, admits no fractional abundance matrix, even when its equations have a nonnegative
solution. -/
example (M' : Matrix (Fin 2) (Fin 1) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ) :
    ¬ IsFractionalAbundance (1 : Matrix (Fin 2) (Fin 2) ℝ) M' F :=
  fun h ↦ (lt_irrefl 2) h.2.2.1
