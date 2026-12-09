/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.LiabilityThresholdScore
import MathlibExt.Probability.Statistics.GaussianSelection

/-!
# Liability threshold score examples

These examples use centered, nonconstant genotypes and a nonzero clinical effect.
They check both case and control residuals and derive the two-individual score from the theorem.
Three-individual examples check a correlation strictly between zero and one, the variance
estimator, and the theorem's normalization identity for posterior residuals.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (caseInd)
open MathlibExt.Probability.FiniteProbability (sxy)
open WantedExt.Biology.LiabilityThresholdScoreWanted

namespace DomainsTest.Biology.LiabilityThresholdScore

private def genotype (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)

private lemma genotype_centered (n : ℕ) : ∑ i, genotype n i = 0 := by
  simp [genotype, Finset.sum_sub_distrib]

private def residuals (i : Fin 3) : ℝ := if i = 0 then 2 else if i = 1 then -3 else 1

private noncomputable def posteriorResiduals (i : Fin 3) : ℝ :=
  if i = 0 then posteriorResidual 1 1 else posteriorResidual 1 0

private lemma posterior_residuals_pos : 0 < sxy posteriorResiduals posteriorResiduals := by
  have hd : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos _ _ _ (by norm_num)
  have hp := gaussianUpperTail_mem_Ioo (-1)
  simp only [neg_neg] at hp
  have hs : posteriorResidual 1 0 < posteriorResidual 1 1 := by
    simp only [posteriorResidual, zero_mul, one_mul, zero_div, sub_zero, zero_sub, sub_self]
    exact lt_trans (neg_neg_of_pos (div_pos hd (sub_pos.mpr hp.2))) (div_pos hd hp.1)
  have hsum : sxy posteriorResiduals posteriorResiduals =
      2 / 3 * (posteriorResidual 1 1 - posteriorResidual 1 0) ^ 2 := by
    norm_num [sxy, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
      posteriorResiduals, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    ring
  rw [hsum]
  exact mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hs))

private lemma three_individual_correlation :
    sampleCorrelation (genotype 1) residuals = 5 / Real.sqrt 28 := by
  norm_num [sampleCorrelation, sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, genotype, residuals,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

example : ltVarianceEstimator (genotype 1) residuals = 28 / 3 := by
  norm_num [ltVarianceEstimator, sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, genotype, residuals,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

example : 0 < sampleCorrelation (genotype 1) residuals ∧
    sampleCorrelation (genotype 1) residuals < 1 := by
  rw [three_individual_correlation]
  have hs : (5 : ℝ) < Real.sqrt 28 := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor
  · exact div_pos (by norm_num) (lt_trans (by norm_num) hs)
  · exact (div_lt_one (lt_trans (by norm_num) hs)).2 hs

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : (n : ℕ) → Fin (n + 2) → Ω → ℝ)
    (hem : ∀ n i, Measurable (e n i))
    (he : ∀ n i, HasLaw (e n i) (gaussianReal 0 1) P)
    (hindep : ∀ n, iIndepFun (e n) P) (ω : Ω)
    (hcase : 0 ≤ 1 + e 1 0 ω)
    (hcontrol : ∀ i : Fin 3, i ≠ 0 → 1 + e 1 i ω < 0) :
    (∑ i, genotype 1 i * posteriorResiduals i) ^ 2 /
      ltVarianceEstimator (genotype 1) posteriorResiduals =
      3 * sampleCorrelation (genotype 1) posteriorResiduals ^ 2 := by
  have hz : (fun i : Fin 3 =>
      posteriorResidual 1 (caseInd (fun x => 1 + e 1 i x) 0 ω)) = posteriorResiduals := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [posteriorResiduals, caseInd, hcase]
    · simp [posteriorResiduals, hi, caseInd, (hcontrol i hi).not_ge]
  have hg : 0 < sxy (genotype 1) (genotype 1) := by
    norm_num [sxy, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
      genotype, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  have h := (liability_threshold_score_test P (fun _ : Unit => 1) (fun _ => 0) 0
    (fun _ _ _ => 1) genotype e genotype_centered hem he hindep).2.2.2.2.2.1 1 ω hg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul,
    mul_one, sub_zero, add_zero] at h
  simpa only [hz, congrFun hz, Nat.reduceAdd, Nat.cast_ofNat] using h (by
    rw [hz]
    exact posterior_residuals_pos)

example : posteriorResidual 1 1 =
    gaussianPDFReal 0 1 1 / cdf (gaussianReal 0 1) 1 := by
  simp [posteriorResidual]

example : posteriorResidual 1 0 =
    -(gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1)) := by
  simp [posteriorResidual]

example : sxy (genotype 0) (genotype 0) = 2 := by
  norm_num [sxy, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
    genotype, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

example : ltVarianceEstimator (genotype 0) (fun i : Fin 2 => if i = 0 then 2 else -3) = 25 / 2 := by
  norm_num [ltVarianceEstimator, sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, genotype,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

example : sampleCorrelation (genotype 0) (fun i : Fin 2 => if i = 0 then 2 else -3) = 1 := by
  norm_num [sampleCorrelation, sxy,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, genotype,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : (n : ℕ) → Fin (n + 2) → Ω → ℝ)
    (hem : ∀ n i, Measurable (e n i))
    (he : ∀ n i, HasLaw (e n i) (gaussianReal 0 1) P)
    (hindep : ∀ n, iIndepFun (e n) P) (ω : Ω)
    (hcase : 0 ≤ 1 + e 0 0 ω) (hcontrol : 1 + e 0 1 ω < 0) :
    HasDerivAt (logLikelihood (fun _ : Fin 2 => 1) (genotype 0)
      (fun i => caseInd (fun x => 1 + e 0 i x) 0 ω))
      (gaussianPDFReal 0 1 1 / cdf (gaussianReal 0 1) 1 +
        gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1)) 0 := by
  have h := (liability_threshold_score_test P (fun _ : Unit => 1) (fun _ => 0) 0
    (fun _ _ _ => 1) genotype e genotype_centered hem he hindep).2.1 0 ω
  simpa [Fin.sum_univ_two, genotype, posteriorResidual, caseInd, hcase, hcontrol.not_ge] using h

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : (n : ℕ) → Fin (n + 2) → Ω → ℝ)
    (hem : ∀ n i, Measurable (e n i))
    (he : ∀ n i, HasLaw (e n i) (gaussianReal 0 1) P)
    (hindep : ∀ n, iIndepFun (e n) P) (ω : Ω)
    (hcontrol : 1 + e 0 0 ω < 0) (hcase : 0 ≤ 1 + e 0 1 ω) :
    HasDerivAt (logLikelihood (fun _ : Fin 2 => 1) (genotype 0)
      (fun i => caseInd (fun x => 1 + e 0 i x) 0 ω))
      (-(gaussianPDFReal 0 1 1 / cdf (gaussianReal 0 1) 1 +
        gaussianPDFReal 0 1 1 / (1 - cdf (gaussianReal 0 1) 1))) 0 := by
  have h := (liability_threshold_score_test P (fun _ : Unit => 1) (fun _ => 0) 0
    (fun _ _ _ => 1) genotype e genotype_centered hem he hindep).2.1 0 ω
  convert! h using 1
  · simp
  · simp [Fin.sum_univ_two, genotype, posteriorResidual, caseInd, hcase, hcontrol.not_ge]

end DomainsTest.Biology.LiabilityThresholdScore
