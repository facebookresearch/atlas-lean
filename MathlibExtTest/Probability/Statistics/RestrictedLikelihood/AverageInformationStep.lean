/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RestrictedLikelihood.AverageInformationOneComponent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact fixtures for the domain and value of the average-information step. -/

open Matrix MathlibExt.Probability.Statistics.LinearModel.AverageInformation
open MathlibExt.Probability.Statistics.LinearModel.AverageInformation.OneComponent

namespace MathlibExtTest.REMLAverageInformationStep

private noncomputable def response : Fin 2 → ℝ := ![7, 1]

private theorem design_injective : Function.Injective design.mulVec := by
  intro u w h
  ext i
  fin_cases i
  simpa [design, mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h 0

private theorem covariance_pos (v : ℝ) (hv : 0 < v) :
    (covarianceAt component (fun _ => v)).PosDef := by
  rw [OneComponent.covarianceAt_eq]
  exact PosDef.diagonal (fun _ => hv)

-- The fitted coordinate has a large response; none of it enters any residual
-- score or information term. The mixed mean argument is deliberately nonzero.
example : precision design (covarianceAt component (fun _ => 3)) = diagonal ![0, 1 / 3] ∧
    logLikelihood design (covarianceAt component (fun _ => 3)) response =
      -(Real.log 3 + 1 / 3) / 2 ∧
    score design component (fun _ => 3) response 0 = -1 / 9 ∧
    observed design component (fun _ => 3) response 0 0 = -1 / 54 ∧
    fisher design component (fun _ => 3) (fun _ => 11) 0 0 = 1 / 18 ∧
    gramInformation design component (fun _ => 3) response 0 0 = 1 / 54 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using precision_eq 3 (by norm_num)
  · simpa [response] using OneComponent.logLikelihood_eq 3 (by norm_num) response
  · norm_num [response] at ⊢
    convert score_information_eq 3 (by norm_num) response (fun _ => 11) using 1 <;>
      norm_num [response]

-- With V = 3 I, the covariance metric is essential: the Euclidean half Gram
-- of the projected column would give 1/162 instead of 1/54.
example : projectedDirections design component (fun _ => 3) response = !![0; 1 / 9] ∧
    gramInformation design component (fun _ => 3) response 0 0 = 1 / 54 := by
  have hp : precision design (covarianceAt component (fun _ => 3)) = diagonal ![0, 1 / 3] := by
    simpa using precision_eq 3 (by norm_num)
  have hy : precision design (covarianceAt component (fun _ => 3)) *ᵥ response = ![0, 1 / 3] := by
    rw [hp]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec_diagonal, response]
  have hD : projectedDirections design component (fun _ => 3) response = !![0; 1 / 9] := by
    rw [projectedDirections, componentRows, hy, hp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [component, Matrix.mul_apply, diagonal, transpose_apply, Function.swap,
        Fin.sum_univ_succ]
  refine ⟨hD, ?_⟩
  rw [gramInformation_eq_projected design component (fun _ => 3)
    (covariance_pos 3 (by norm_num)) design_injective response, hD, OneComponent.covarianceAt_eq]
  norm_num [Matrix.mul_apply, diagonal, transpose_apply, Fin.sum_univ_succ,
    vecMul, dotProduct, Function.swap, Matrix.vecHead, Matrix.vecTail]

-- Starting with positive variance and nonsingular information does not keep
-- the next variance positive. There is no unconditional convergence theorem.
example : rawStep? design component (fun _ => 3) response = some (fun _ => -3) := by
  rw [rawStep_eq 3 (by norm_num) response (by norm_num [response])]
  congr 1
  funext i
  norm_num [response]

private noncomputable def singularComponent : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => diagonal ![1, 0]

-- The covariance is singular, not merely the information. Returning a raw
-- numerical default from the totalized inverse would be incorrect.
example : rawStep? design singularComponent (fun _ => 1) response = none := by
  apply rawStep_none_of_not_posDef
  intro h
  have hd := h.det_pos
  norm_num [covarianceAt, singularComponent, det_diagonal, Fin.sum_univ_succ,
    Fin.prod_univ_succ] at hd

-- With a positive covariance but a zero design column, the weighted fixed-effect
-- Gram is singular and the guarded step is not defined.
example : rawStep? (0 : Matrix (Fin 2) (Fin 1) ℝ) component (fun _ => 1) response = none := by
  have hi : ¬ Function.Injective (0 : Matrix (Fin 2) (Fin 1) ℝ).mulVec := by
    intro h
    have he : (fun _ : Fin 1 => (0 : ℝ)) = (fun _ => 1) := h (by simp)
    exact zero_ne_one (congrFun he 0)
  simp [rawStep?, hi]

private noncomputable def twoComponents : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, !![1, 1; 1, 1]]
private noncomputable def weights : Fin 2 → ℝ := ![1, 0]

private theorem cov : covarianceAt twoComponents weights = covarianceAt component (fun _ => 1) := by
  simp [covarianceAt, twoComponents, weights, component, Fin.sum_univ_succ]

private theorem hp : precision design (covarianceAt twoComponents weights) = diagonal ![0, 1] := by
  rw [cov]
  simpa using precision_eq 1 (by norm_num)

-- The two unprojected columns are independent, but their difference lies in
-- the fitted direction. The information is singular despite nonsingular V.
example : (componentRows design twoComponents weights response).det = -1 ∧
    projectedDirections design twoComponents weights response = !![0, 0; 1, 1] ∧
    gramInformation design twoComponents weights response = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] ∧
    ¬ IsUnit (gramInformation design twoComponents weights response) ∧
    rawStep? design twoComponents weights response = none := by
  have hy : precision design (covarianceAt twoComponents weights) *ᵥ response = ![0, 1] := by
    rw [hp]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec_diagonal, response]
  have hU : componentRows design twoComponents weights response = !![0, 1; 1, 1] := by
    unfold componentRows
    rw [hy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twoComponents, mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_succ]
  have hD : projectedDirections design twoComponents weights response = !![0, 0; 1, 1] := by
    rw [projectedDirections, hp, hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, diagonal, transpose_apply, Fin.sum_univ_succ]
  have hG : gramInformation design twoComponents weights response =
      !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
    rw [gramInformation, hp, hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, diagonal, transpose_apply, Fin.sum_univ_succ,
        vecMul, dotProduct, Function.swap, Matrix.vecHead, Matrix.vecTail]
  refine ⟨?_, hD, hG, ?_, ?_⟩
  · rw [hU, det_fin_two_of]
    norm_num
  · intro hunit
    have hv : (covarianceAt twoComponents weights).PosDef := cov ▸
      covariance_pos 1 (by norm_num)
    have hi := (gramInformation_unit_iff design twoComponents weights hv
      design_injective response).mp hunit
    rw [hD] at hi
    have he : (!![0, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] =
        (!![0, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] := by
      ext i
      fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ]
    have h01 := congrFun (hi he) 0
    norm_num at h01
  · simp [rawStep?, hG, det_fin_two_of]

end MathlibExtTest.REMLAverageInformationStep
