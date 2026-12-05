/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

private noncomputable abbrev coin : Measure Bool := (PMF.uniformFintype Bool).toMeasure

private theorem coinIntegral (f : Bool → ℝ) : coin[f] = (f true + f false) / 2 := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  norm_num [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv, div_eq_mul_inv]
  ring

private def observation (ω : Bool) : Fin 1 → ℝ := fun _ ↦ if ω then 3 else 1

private def target (ω : Bool) : Fin 2 → ℝ := ![5 + 2 * observation ω 0, 4 - observation ω 0]

private def trueSlope : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![2, -1] : Fin 2 → ℝ) i

private theorem observationCovariance : crossCovariance coin observation observation = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  change cov[fun ω ↦ observation ω 0, fun ω ↦ observation ω 0; coin] = _
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  norm_num [coinIntegral, observation, Matrix.one_apply]

private theorem observationPosDef : (crossCovariance coin observation observation).PosDef := by
  rw [observationCovariance]
  exact Matrix.PosDef.one

-- A rectangular slope with nonzero observation and target means, under a discrete law.
private theorem coinSlope : slope coin target observation = trueSlope := by
  rw [slope, observationCovariance, inv_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [crossCovariance, Matrix.of_apply, trueSlope] <;>
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete] <;>
    norm_num [coinIntegral, target, observation]

private theorem coinIntercept : intercept coin target observation = ![5, 4] := by
  rw [intercept, coinSlope]
  funext i
  fin_cases i <;>
    norm_num [vectorMean, trueSlope, target, observation, coinIntegral, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one]

private theorem coinOptimalResidual (ω : Bool) :
    affineResidual target observation trueSlope ![5, 4] ω = 0 := by
  funext i
  simp only [affineResidual, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, trueSlope, Matrix.of_apply]
  cases ω <;> fin_cases i <;> norm_num [target, observation]

-- The exact fit has zero risk under this non-Gaussian law; no other coefficient pair does.
private theorem coinOptimalRisk :
    meanSquare coin (affineResidual target observation trueSlope ![5, 4]) = 0 := by
  simp [meanSquare, coinOptimalResidual]

example (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) :
    meanSquare coin (affineResidual target observation A b) = 0 ↔
      A = trueSlope ∧ b = ![5, 4] := by
  have h := affineMMSE_meanSquare_le_and_eq_iff (X := target) (Y := observation)
    (fun _ ↦ MemLp.of_discrete) (fun _ ↦ MemLp.of_discrete) observationPosDef A b
  dsimp only at h
  simpa only [coinSlope, coinIntercept, coinOptimalRisk] using h.2

-- A wrong intercept adds a rank-one error second moment, including its off-diagonal entries.
example : secondMoment coin (affineResidual target observation trueSlope ![4, 6]) 0 1 = -2 := by
  have h := affineMMSE_secondMoment_gap (X := target) (Y := observation)
    (fun _ ↦ MemLp.of_discrete) (fun _ ↦ MemLp.of_discrete) observationPosDef trueSlope ![4, 6]
  dsimp only at h
  rw [coinSlope, coinIntercept, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero] at h
  rw [h, Matrix.add_apply, Matrix.vecMulVec_apply]
  simp only [secondMoment, Matrix.of_apply, coinOptimalResidual, Pi.zero_apply, zero_mul,
    integral_zero, zero_add]
  change (vectorMean coin target 0 - ((trueSlope *ᵥ vectorMean coin observation) 0 + 4)) *
    (vectorMean coin target 1 - ((trueSlope *ᵥ vectorMean coin observation) 1 + 6)) = -2
  norm_num [vectorMean, trueSlope, target, observation, coinIntegral, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one]
