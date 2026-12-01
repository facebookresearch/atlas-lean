/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PowerLawEnrichmentCalibration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for power-law calibration and spillover compensation -/

namespace DomainsTest.Biology.Omics.PowerLawEnrichmentCalibration

open Domains.Biology.Omics.PowerLawEnrichmentCalibration Matrix

private def raw : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i ↦ if i = 0 then ![-7, -10007, 9993] else ![-40, -40, -40]

private theorem raw_min : rowMinimum (by decide : 0 < 3) (raw 0) = -10007 := by
  apply le_antisymm
  · exact rowMinimum_le (by decide) (raw 0) 1
  · apply Finset.le_inf'
    intro j _
    fin_cases j <;> norm_num [raw]

private theorem const_min : rowMinimum (by decide : 0 < 3) (raw 1) = -40 := by
  apply le_antisymm
  · exact rowMinimum_le (by decide) (raw 1) 0
  · apply Finset.le_inf'
    intro j _
    fin_cases j <;> norm_num [raw]

private noncomputable def score (p v₁ v₂ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  calibratedScore (by decide : 0 < 3) raw (fun _ ↦ p) (fun _ ↦ v₁) (fun _ ↦ v₂)

-- The minimum is the middle sample of the first row. The other row has a different baseline.
example : score 2 2 4 0 0 = 1 / 2 ∧ score 2 2 4 0 1 = 0 ∧ score 2 2 4 0 2 = 2 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- A real exponent rather than a natural exponent: the last sample has normalized excess four.
example : score (1 / 2) 2 4 0 2 = 1 / 4 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale, ← Real.sqrt_eq_rpow]

-- Changing only the divisor from 5000 to 10000 changes the answer quadratically.
example : calibratedScore (by decide) raw (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 4) 10000 0 0 =
    1 / 8 := by
  simp only [calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw]

-- All the samples of a constant row score zero. The training baseline is not an absolute fraction.
example (j : Fin 3) : score 2 2 4 1 j = 0 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, const_min]
  fin_cases j <;> norm_num [raw, xCellScale]

example : score 2 2 4 0 1 ≠ 1 / 125 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- Empty cohorts have an empty score-index type, not a synthetic minimum of zero.
example : IsEmpty (Fin 0) := inferInstance
example : ¬ ∃ h : 0 < 0, rowMinimum h (fun _ : Fin 0 ↦ (0 : ℝ)) = 0 := by
  rintro ⟨h, _⟩
  exact (lt_irrefl 0) h

-- A nonvacuous ideal response at fraction 1/8, inside the paper's fitting range.
example : score 2 4 8 0 0 = 1 / 8 := by
  apply calibratedScore_eq_abundance xCellScale_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [raw_min]
  norm_num [raw, xCellScale, ← Real.sqrt_eq_rpow]

-- Translate only the first row; the general invariance includes negative offsets.
example : calibratedScore (by decide) (Matrix.of fun i j ↦ raw i j + (if i = 0 then -31 else 0))
    (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 4) xCellScale = score 2 2 4 :=
  calibratedScore_add_row_offsets _ _ _ _ _ _ _

-- At exponent zero even the minimum scores 1/8; a negative exponent reverses positive scores.
example : score 0 2 4 0 1 = 1 / 8 ∧ score (-1) 2 4 0 2 < score (-1) 2 4 0 0 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- Either zero divisor collapses a nonminimal score. One negative divisor flips its sign.
example : score 2 0 4 0 0 = 0 ∧ score 2 2 0 0 0 = 0 ∧
    score 2 (-2) 4 0 0 = -(1 / 2) ∧ score 2 2 (-4) 0 0 = -(1 / 2) := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- A positive linear slope alone cannot imply exact fraction recovery without the raw response law.
example : score 2 4 8 0 2 ≠ 1 / 8 := by
  simp only [score, calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

private def reference : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![8, 6], ![1, 4]]

private noncomputable def K := spilloverMatrix reference (fun _ _ ↦ true)

-- Different diagonals distinguish row normalization from column normalization. The upper entry
-- saturates the cap before attenuation; the lower entry does not. The diagonal is never halved.
example : K 0 0 = 1 ∧ K 1 1 = 1 ∧ K 0 1 = 1 / 4 ∧ K 1 0 = 1 / 8 := by
  norm_num [K, spilloverMatrix, reference, Matrix.diag, min_def]

example : spilloverMatrix reference (fun _ _ ↦ false) 1 0 1 = 0 ∧
    spilloverMatrix reference (fun _ _ ↦ true) 0 0 1 = 0 ∧
    spilloverMatrix reference (fun _ _ ↦ true) 0 1 1 = 1 := by
  norm_num [spilloverMatrix, reference, Matrix.diag]

-- Parents 0 and 1; children 2,3 share parent 0; child 4 has parent 1.
private def hierarchy : Fin 5 → Option (Fin 5) := ![none, none, some 0, some 0, some 1]

example : compensationAllowed hierarchy 0 1 = true ∧ compensationAllowed hierarchy 1 2 = false ∧
    compensationAllowed hierarchy 2 0 = false ∧ compensationAllowed hierarchy 2 1 = true ∧
    compensationAllowed hierarchy 2 3 = true ∧ compensationAllowed hierarchy 2 4 = false := by
  decide

-- A feasible, non-unit-sum vector fits a nonsymmetric spillover system exactly. Its second
-- observed coordinate is spillover, not a second nonzero compensated coordinate.
example : IsCompensation K ![2, 1 / 4] ![2, 0] := by
  apply isCompensation_of_exact
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, K,
      spilloverMatrix, reference, Matrix.diag, min_def]

-- Norm-discrimination control: a (3,4) residual has Euclidean norm squared 25, not 16.
example : compensationResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 4] 0 ^ 2 = 25 := by
  rw [compensationResidual, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

-- The 25% reference is normalized to one if the pre-diagonal response is the second divisor.
example : score 2 2 2 0 0 = 1 := by
  apply calibratedScore_eq_one_of_reference (by norm_num) (by norm_num)
  simp only [shiftedScore, of_apply, raw_min]
  norm_num [raw, xCellScale]

-- A singleton has a minimum but no within-row variation.
example (a : Fin 1 → ℝ) : rowMinimum (by decide) a = a 0 := by
  obtain ⟨j, hj⟩ := rowMinimum_attained (by decide : 0 < 1) a
  simpa [Subsingleton.elim j 0] using hj.symm

-- At scale zero total division collapses the transform; with a negative scale and unit
-- exponent even a positive raw excess becomes negative.
example : calibratedScore (by decide) raw (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 0 0 0 = 0 ∧
    calibratedScore (by decide) raw (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) (-5000) 0 0 = -1 / 4 := by
  simp only [calibratedScore, shiftedScore, of_apply, raw_min]
  norm_num [raw]

-- The constrained optimum need not have zero residual: the unconstrained identity fit
-- (−3,4) is infeasible, whereas (0,4) attains the least feasible residual length, three.
example : IsCompensation (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-3, 4] ![0, 4] ∧
    ¬ IsCompensation (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-3, 4] ![-3, 4] := by
  constructor
  · refine ⟨fun i ↦ ?_, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    · fin_cases i <;> norm_num
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_mulVec, Pi.sub_apply]
      norm_num
      have hy₀ : 0 ≤ y 0 := hy 0
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - 4)]
  · intro h
    have h₀ := h.1 0
    norm_num at h₀

-- Feasibility alone does not suffice: zero has positive residual for a nonzero exact target.
example : ¬ IsCompensation (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 4] 0 := by
  intro h
  have hpos : (0 : Fin 2 → ℝ) ≤ ![3, 4] := by intro i; fin_cases i <;> norm_num
  have hle := isMinOn_iff.mp h.2 ![3, 4] hpos
  simp [compensationResidual] at hle

end DomainsTest.Biology.Omics.PowerLawEnrichmentCalibration
