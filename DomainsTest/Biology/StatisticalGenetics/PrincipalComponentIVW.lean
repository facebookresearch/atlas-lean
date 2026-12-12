/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PrincipalComponentIVW
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Domains.Biology.StatisticalGenetics.PrincipalComponentIVW

private noncomputable def corr : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]

private theorem corr_symm : corr.IsSymm := by
  apply IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

-- Equal standardized exposures (1,2)/(1,2) leave the correlation weights unchanged, whereas
-- the covariance has unequal marginal variances. Confusing these two matrices changes the slope.
example : weightedCorrelation ![1, 2] ![1, 2] corr 0 1 = 1/2 ∧
    outcomeCov ![1, 2] corr 0 1 = 1 := by norm_num [weightedCorrelation, outcomeCov, corr]

-- The full PCA path, without computing a particular eigenbasis, recovers correlated GLS.
example : pcIVW ![1, 2] ![2, -1] ![1, 2] corr_symm (le_refl 2) = 3/4 := by
  rw [pcIVW_full]
  have hinv : (outcomeCov ![1, 2] corr)⁻¹ = !![4/3, -(1/3); -(1/3), 1/3] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, outcomeCov, corr, Matrix.one_apply]
  norm_num [correlatedIVW, hinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- With zero exposure signal there is no positive weighted variance to explain. The explicit
-- no-crossing convention retains all coordinates rather than dividing by zero.
example : componentCount (0 : Fin 2 → ℝ) ![1, 2] corr_symm (99/100) = Fin.last 2 := by
  have hzero : weightedCorrelation (0 : Fin 2 → ℝ) ![1, 2] corr = 0 := by
    ext i j
    simp [weightedCorrelation]
  simp [componentCount, hzero]

-- Retaining no directions carries no information, even with nonzero original associations.
example : pcIVW ![1, 2] ![2, -1] ![1, 2] corr_symm (Nat.zero_le 2) = 0 := by
  rw [pcIVW_eq_compressed]
  simp [correlatedIVW, dotProduct]
