/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TwoStagePenalizedLSGRN
import Mathlib.Tactic.NormNum

/-! # Checks for the two-stage gene regulatory estimator -/

open Matrix GeneRegulatoryNetwork.TwoStage
open MathlibExt.Probability.Statistics.LinearModel

-- A marker with a nonzero own-gene effect may not contribute to the profiled error.
example (Y : Matrix (Fin 2) (Fin 1) ℝ) (τ : Fin 1 → ℝ) :
    objective (1 : Matrix (Fin 2) (Fin 2) ℝ) Y 0 Finset.univ τ 3 0 0 = 0 := by
  have he : IsEmpty {j : Fin 1 // j ≠ 0} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
  letI := he
  let C := cisDesign (1 : Matrix (Fin 2) (Fin 2) ℝ) Finset.univ
  have hC : C * Cᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, cisDesign, Matrix.mul_apply,
      Finset.sum_coe_sort, Fin.sum_univ_two, Matrix.one_apply]
  have hG : Cᵀ * C = 1 := by
    ext i j
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    fin_cases i <;> fin_cases j <;> norm_num [C, cisDesign, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]
  have hH : residualMatrix C = 0 := by
    rw [residualMatrix, olsMatrix_eq, hG, inv_one, Matrix.one_mul, hC, sub_self]
  change WeightedLasso.loss (residualMatrix C * _) (residualMatrix C *ᵥ _) _ _ = _
  rw [hH, Matrix.zero_mul, Matrix.zero_mulVec]
  simp [WeightedLasso.loss]

-- The non-target column has expression six; tuning one halves it for the scalar unit design.
example : fittedRegulators (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.of fun _ => ![7, 6]) (0 : Fin 2) (fun _ => 1) 0 ⟨1, by decide⟩ = 3 := by
  norm_num [fittedRegulators, Cslib.MachineLearning.LeastSquares.ridgeEstimate,
    Matrix.inv_subsingleton, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    Matrix.one_apply, Ring.inverse_eq_inv]

-- A pilot of magnitude two gives inverse weight one half when δ = 1.
example (k : Fin 2) (j : {i : Fin 2 // i ≠ k}) :
    adaptiveWeights k (fun _ => Units.mk0 (2 : ℝ) (by norm_num)) 1 j = 1 / 2 := by
  norm_num [adaptiveWeights, Real.rpow_neg_one]
