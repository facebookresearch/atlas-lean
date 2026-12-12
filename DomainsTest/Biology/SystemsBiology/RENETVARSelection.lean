/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RENETVARSelection
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Empirical slopes, undefined scores, tied candidate steps and first-increase stopping -/

open Domains.Biology.RecursiveElasticNetVAR MathlibExt.Probability.Statistics.ElasticNet
open MathlibExt.Probability.FiniteProbability Matrix Set

noncomputable section

private def series : Fin 4 → Fin 1 → ℝ := fun t _ => ![2, 3, 4, 3] t

private theorem series_admissible : AdmitsStandardization series := by
  refine ⟨by decide, fun k => ?_⟩
  norm_num [series, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three]

private theorem design_eq : lagDesign series = (fun t _ => ![-1, 0, 1] t : Matrix (Fin 3) (Fin 1) ℝ)
    := by
  funext t k
  fin_cases t <;> norm_num [lagDesign, series, sampleZScore, sampleVarUnbiased_eq_sum_div,
    sampleMean_eq_sum_div, Fin.sum_univ_three]

private theorem response_eq (j : Fin 1) :
    centeredResponse series j = (![-1 / 3, 2 / 3, -1 / 3] : Fin 3 → ℝ) := by
  funext t
  fin_cases t <;> norm_num [centeredResponse, series, sampleMean_eq_sum_div, Fin.sum_univ_three]

-- With λ₁=0, λ₂=1 the uncentered normal equation gives 30/(29+1)=1. Centering the
-- lagged predictors and next-time responses gives zero covariance and fitted slope zero.
example (b : Fin 1 → ℝ) :
    (IsMinOn (weightedObjective (fun t k => series t.castSucc k : Matrix (Fin 3) (Fin 1) ℝ)
      (fun t => series t.succ 0) 0 1 1) univ b ↔ b 0 = 1) ∧
    (IsMinOn (weightedObjective (lagDesign series) (centeredResponse series 0) 0 1 1) univ b ↔
      b 0 = 0) := by
  rw [design_eq, response_eq]
  constructor
  · constructor
    · intro h
      have hl := isMinOn_univ_iff.mp h ![1]
      norm_num [series, weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one] at hl
      nlinarith [sq_nonneg (b 0 - 1)]
    · intro h; apply isMinOn_univ_iff.mpr; intro v
      norm_num [series, weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, h]
      nlinarith [sq_nonneg (v 0 - 1)]
  · constructor
    · intro h
      have hl := isMinOn_univ_iff.mp h 0
      norm_num [weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one] at hl
      nlinarith [sq_nonneg (b 0)]
    · intro h; apply isMinOn_univ_iff.mpr; intro v
      norm_num [weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, h]
      nlinarith [sq_nonneg (v 0)]

-- A constant lag column cannot have unit sample deviation; no empirical fit is admitted.
example (B : ℕ → Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ IsEmpiricalVARFit (N := 3) (fun _ _ => 7) 0 1 ⟨1, by norm_num⟩ false B := by
  intro h
  have hv := h.1.2 0
  norm_num [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_three] at hv

-- Keep the tie at rounds 1 and 2, reject the increase at round 3, and do not look ahead to 0.
example : retainedRound (fun i => match i with | 0 => 5 | 1 | 2 => 3 | 3 => 4 | _ => 0) 4 = 2 := by
  norm_num [retainedRound]

-- An invalid initial model does not win by a fictitious later improvement.
example : retainedScore (fun i => if i = 0 then ⊤ else 0) 2 = ⊤ := by simp [retainedScore]

-- A zero residual variance is never assigned a finite logarithmic criterion.
example (r : NNReal) : modelCriterion false (0 : Matrix (Fin 3) (Fin 1) ℝ) 0 r 0 = ⊤ := by
  simp [modelCriterion, dotProduct]
