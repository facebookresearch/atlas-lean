/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.FundamentalMatrixMomentsFundamentalMatrixOccupancyMean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Tests for occupancy times from the fundamental matrix

A two-stage life cycle with transient matrix `!![1/2, 0; 1/4, 1/2]`: the columns sum to
`3/4` and `1/2` and the spectral radius is below `1`, so the expected occupancy times are the
entries of the fundamental matrix, `!![2, 0; 1, 2]`.
-/

namespace DomainsTest.Biology.Ecology.FundamentalMatrixMomentsFundamentalMatrixOccupancyMean

open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
open scoped Topology

noncomputable def testU : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 0; 1/4, 1/2]

private theorem testU_e00 : testU 0 0 = 1/2 := rfl
private theorem testU_e01 : testU 0 1 = 0 := rfl
private theorem testU_e10 : testU 1 0 = 1/4 := rfl
private theorem testU_e11 : testU 1 1 = 1/2 := rfl

private theorem testU_nonneg : ∀ i j, 0 ≤ testU i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [testU]

private theorem testU_sub : ∀ j, ∑ i, testU i j ≤ 1 := by
  intro j
  fin_cases j <;> simp [testU, Fin.sum_univ_two] <;> norm_num

open scoped ENNReal NNReal in
private theorem testU_specRadius :
    spectralRadius ℂ (testU.map (algebraMap ℝ ℂ)) < 1 := by
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have hmap : testU.map (algebraMap ℝ ℂ) = testU.map Complex.ofReal := rfl
  rw [hmap]
  have hcoe : ∀ x : ℝ, (‖(Complex.ofReal x : ℂ)‖₊ : ℝ) = ‖x‖ := fun x => by
    change ‖Complex.ofReal x‖ = ‖x‖
    exact Complex.norm_real x
  have hrow : ∀ i : Fin 2, (∑ j, ‖(testU.map Complex.ofReal) i j‖₊) ≤ (3/4 : ℝ≥0) := by
    intro i
    fin_cases i
    · rw [Fin.sum_univ_two]
      change ‖(testU.map Complex.ofReal) 0 0‖₊ + ‖(testU.map Complex.ofReal) 0 1‖₊ ≤ 3/4
      rw [Matrix.map_apply, Matrix.map_apply, testU_e00, testU_e01,
        ← NNReal.coe_le_coe, NNReal.coe_add, hcoe, hcoe]
      norm_num [Real.norm_eq_abs]
    · rw [Fin.sum_univ_two]
      change ‖(testU.map Complex.ofReal) 1 0‖₊ + ‖(testU.map Complex.ofReal) 1 1‖₊ ≤ 3/4
      rw [Matrix.map_apply, Matrix.map_apply, testU_e10, testU_e11,
        ← NNReal.coe_le_coe, NNReal.coe_add, hcoe, hcoe]
      norm_num [Real.norm_eq_abs]
  calc spectralRadius ℂ (testU.map Complex.ofReal) ≤ ‖testU.map Complex.ofReal‖₊ :=
        spectralRadius_le_nnNorm _
    _ ≤ ((3/4 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
        exact Finset.sup_le (fun i _ => hrow i)
    _ < 1 := by
        rw [ENNReal.coe_lt_one_iff]
        norm_num

theorem testU_occupancy_diag :
    (∑' l : List (Fin 2), pathWeight testU 0 l * (occCount 0 l 0 : ℝ)) = 2 := by
  have h := fundamentalMatrix_occupancy_mean testU testU_nonneg testU_sub testU_specRadius 0 0
  rw [h]
  simp [testU, fundamentalMatrix, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
  norm_num

theorem testU_occupancy_offdiag :
    (∑' l : List (Fin 2), pathWeight testU 1 l * (occCount 1 l 0 : ℝ)) = 0 := by
  have h := fundamentalMatrix_occupancy_mean testU testU_nonneg testU_sub testU_specRadius 0 1
  rw [h]
  simp [testU, fundamentalMatrix, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]

theorem testU_occupancy_offdiag_transpose :
    (∑' l : List (Fin 2), pathWeight testU 0 l * (occCount 0 l 1 : ℝ)) = 1 := by
  have h := fundamentalMatrix_occupancy_mean testU testU_nonneg testU_sub testU_specRadius 1 0
  rw [h]
  simp [testU, fundamentalMatrix, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
  norm_num

theorem testU_occupancy_nonneg (i j : Fin 2) :
    0 ≤ ∑' l : List (Fin 2), pathWeight testU j l * (occCount j l i : ℝ) := by
  rw [fundamentalMatrix_occupancy_mean testU testU_nonneg testU_sub testU_specRadius i j]
  exact Matrix.inv_one_sub_nonneg testU_nonneg testU_specRadius i j

end DomainsTest.Biology.Ecology.FundamentalMatrixMomentsFundamentalMatrixOccupancyMean
