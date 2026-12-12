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
  have h₁ : (3 : WithTop ℝ) ≤ 5 := WithTop.coe_le_coe.mpr (by norm_num : (3 : ℝ) ≤ 5)
  have h₂ : ¬ (4 : WithTop ℝ) ≤ 3 := not_le.mpr
    (WithTop.coe_lt_coe.mpr (by norm_num : (3 : ℝ) < 4))
  simp [retainedRound, h₁, h₂]

-- An invalid initial model does not win by a fictitious later improvement.
example : retainedScore (fun i => if i = 0 then ⊤ else 0) 2 = ⊤ := by simp [retainedScore]

-- A zero residual variance is never assigned a finite logarithmic criterion.
example (r : NNReal) : modelCriterion false (0 : Matrix (Fin 3) (Fin 1) ℝ) 0 r 0 = ⊤ := by
  simp [modelCriterion, dotProduct]

private def emptyFit : CandidateRound (Fin 1) 1 where
  candidate := fun _ a => (if a = 0 then 0 else 2, 0)
  chosen := fun _ => 1

-- Run two ridge choices, two knots and two rounds on the four observations above. Every
-- candidate has the same zero optimum for the standardized, orthogonal response. Both
-- criterion and grid ties are accepted; the differing knots still have to be true minimizers.
example : IsRENETFit series ⟨1, by norm_num⟩ false false 1
    (fun i : Fin 2 => if i = 0 then 1 else 2) (fun _ _ => emptyFit) 1 0 := by
  have hmin (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (w : Fin 1 → ℝ) (hw : 0 ≤ w 0)
      (j : Fin 1) : IsMinOn (weightedObjective (lagDesign series) (centeredResponse series j)
        a r w) univ 0 := by
    apply isMinOn_univ_iff.mpr
    intro v
    rw [design_eq, response_eq]
    norm_num [weightedObjective, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one]
    nlinarith [mul_nonneg ha (mul_nonneg hw (abs_nonneg (v 0))),
      mul_nonneg hr (sq_nonneg (v 0)), sq_nonneg (v 0)]
  have hval (r : NNReal) (j : Fin 1) :
      modelCriterion false (lagDesign series) (centeredResponse series j) r 0 =
        ((3 + 3 * Real.log (2 / 9) : ℝ) : WithTop ℝ) := by
    rw [design_eq, response_eq]; norm_num [modelCriterion, activeDegreesOfFreedom, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_one]
  have hm (r : NNReal) : emptyFit.matrix false r = 0 := by
    funext i j; simp [CandidateRound.matrix, reported, emptyFit]
  have hsum (r : NNReal) : summedCriterion emptyFit false false (lagDesign series)
      (centeredResponse series) r = ((3 + 3 * Real.log (2 / 9) : ℝ) : WithTop ℝ) := by
    simpa [summedCriterion, reported, emptyFit] using hval r 0
  refine ⟨series_admissible, ?_, ?_, ?_, ?_⟩
  · intro k n _ j a
    constructor
    · cases n with
      | zero => exact hmin _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) _ zero_le_one j
      | succ n =>
        exact hmin _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) _ (weight_pos _ _).le j
    · simp [emptyFit, reported]
  · simp only [retainedScore, hsum, WithTop.coe_ne_top, ite_false]
    exact WithTop.coe_ne_top
  · intro k; simp [hsum, retainedScore]
  · exact (hm _).symm
