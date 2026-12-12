/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.MTAGEstimator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-trait MTAG examples -/

open Matrix Domains.Biology.StatisticalGenetics.MTAG
open MathlibExt.Probability.Statistics.ScalarGLS

private noncomputable def genetic : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 3/4]
private noncomputable def noise : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1/2]

private theorem residual_eq_one : residualCov genetic noise 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [residualCov, genetic, noise, diagonal_apply]

-- Correlation borrows signal even when the observed target effect is zero.
example : estimator genetic noise 0 ![0, 1] = 2/5 := by
  rw [estimator, residual_eq_one]
  norm_num [weights, loading, genetic, dotProduct, Fin.sum_univ_two]

-- In the same case, unit response holds and variance strictly improves from 1 to 4/5.
example : (loading genetic 0 ⬝ᵥ (residualCov genetic noise 0)⁻¹ *ᵥ loading genetic 0)⁻¹ = 4/5 ∧
    (4/5 : ℝ) < noise 0 0 := by
  rw [residual_eq_one]
  norm_num [loading, genetic, noise, dotProduct, Fin.sum_univ_two]

-- In estimating Ω the error covariance is subtracted separately for each SNP, including off-diagonal.
example : geneticCovEstimate ![![1, 2], ![3, 4]] ![!![1, 1; 1, 1], !![2, 3; 3, 5]] 0 1 = 5 := by
  norm_num [geneticCovEstimate, Fin.sum_univ_two]
