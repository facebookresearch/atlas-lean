/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffect

/-!
# Tests for the standardized annotation effect size

This module instantiates `standardizedEffect_spec` on a two-SNP fair-coin model with
annotations `(1, 1)` and `(1, 0)` and coefficients `(0, 1)`, and checks every clause on
concrete values: variances `(1, 0)`, expected chi-squared statistic 2, total heritability 1,
annotation SDs `(0, 1 / 2)`, standardized effects `(0, 1)`, and the rescaling, shift and trait
invariances.
-/

namespace DomainsTest.Biology.StratifiedLDScoreStandardizedEffect

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics
open WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted
open scoped ENNReal

/-- The fair-coin measure on the two-point sample space. -/
noncomputable def μTest : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure μTest := by
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hcard : ENat.card (Fin 2) = 2 := by simp
  constructor
  simp only [μTest, smul_apply, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
    smul_eq_mul, hcard]
  exact ENNReal.inv_mul_cancel h0 htop

/-- Integrals over the fair coin are unweighted averages of the two values. -/
theorem integral_μTest (f : Fin 2 → ℝ) :
    ∫ ω, f ω ∂μTest = (f 0 + f 1) / 2 := by
  have hc : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp
  simp only [μTest]
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, Fin.sum_univ_two,
    hc, smul_eq_mul]
  ring

/-- Random per-SNP effects: SNP 0 takes values `±1`, SNP 1 is zero. -/
def betaTest : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![0, 0]]

/-- No environmental noise. -/
def epsTest : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

/-- Per-SNP variances `(1, 0)`. -/
def sigma2Test : Fin 2 → ℝ := ![1, 0]

/-- Annotations: an all-ones base column and a `(1, 0)` column. -/
def aTest : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]

/-- Coefficients `(0, 1)`. -/
def tauTest : Fin 2 → ℝ := ![0, 1]

/-- A standardized genotype matrix with both columns `(1, -1)`. -/
def XTest : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![-1, -1]]

private theorem memLp_betaTest (k : Fin 2) : MemLp (betaTest k) 2 μTest := by
  apply MeasureTheory.MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable _
  apply ae_of_all
  rw [Fin.forall_fin_two]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩

private theorem memLp_epsTest (i : Fin 2) : MemLp (epsTest i) 2 μTest := by
  apply MeasureTheory.MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable _
  apply ae_of_all
  rw [Fin.forall_fin_two]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩

/-- The two-SNP random-effects model on the fair coin. -/
def DTest : StratifiedLDScore.Model μTest 2 2 where
  sigma2 := sigma2Test
  sigmaE2 := 0
  beta := betaTest
  eps := epsTest
  memLp_beta := memLp_betaTest
  memLp_eps := memLp_epsTest
  integral_beta_mul := by
    intro k l
    fin_cases k <;> fin_cases l <;> norm_num [integral_μTest, betaTest, sigma2Test]
  integral_eps_mul := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> norm_num [integral_μTest, epsTest]
  integral_beta_mul_eps := by
    intro k i
    fin_cases k <;> fin_cases i <;> norm_num [integral_μTest, betaTest, epsTest]

private theorem DTest_beta : DTest.beta = betaTest := rfl

private theorem DTest_sigma2 : DTest.sigma2 = sigma2Test := rfl

private theorem DTest_eps : DTest.eps = epsTest := rfl

private theorem DTest_sigmaE2 : DTest.sigmaE2 = 0 := rfl

private theorem hσTest : ∀ j, DTest.sigma2 j = ∑ c, tauTest c * aTest j c := by
  intro j
  fin_cases j <;> norm_num [Fin.sum_univ_two, DTest_sigma2, sigma2Test, tauTest, aTest]

private theorem hcenteredTest : ∀ j, ∫ ω, DTest.beta j ω ∂μTest = 0 := by
  intro j
  fin_cases j <;> norm_num [integral_μTest, DTest_beta, betaTest]

private theorem hhTest : ∑ j ∈ Finset.univ, DTest.sigma2 j ≠ 0 := by
  norm_num [Fin.sum_univ_two, DTest_sigma2, sigma2Test]

private theorem tauTest_0 : tauTest 0 = 0 := by simp [tauTest]

private theorem tauTest_1 : tauTest 1 = 1 := by simp [tauTest]

private theorem cardTest : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by
  simp [Finset.card_univ, Fintype.card_fin]

private theorem aTest_base_one : ∀ j, aTest j 0 = 1 := by
  intro j
  fin_cases j <;> simp [aTest]

/-- SNP 0 has variance 1. -/
theorem varianceTest_0 : ProbabilityTheory.variance (DTest.beta 0) μTest = 1 := by
  obtain ⟨hvar, _, _, _, _, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have h := hvar 0
  norm_num [h, Fin.sum_univ_two, aTest, tauTest]

/-- SNP 1 has variance 0. -/
theorem varianceTest_1 : ProbabilityTheory.variance (DTest.beta 1) μTest = 0 := by
  obtain ⟨hvar, _, _, _, _, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have h := hvar 1
  norm_num [h, Fin.sum_univ_two, aTest, tauTest]

/-- Total heritability over both SNPs is 1. -/
theorem sumTest : ∑ j ∈ Finset.univ, DTest.sigma2 j = 1 := by
  norm_num [Fin.sum_univ_two, DTest_sigma2, sigma2Test]

/-- The SD of the `(1, 0)` annotation over both SNPs is `1 / 2`. -/
theorem sdTest_1 : annotationSD Finset.univ aTest 1 = 1 / 2 := by
  have hmean : Finset.univ.expect (fun k => aTest k 1) = 1 / 2 := by
    rw [Finset.expect_eq_sum_div_card, Fin.sum_univ_two]
    norm_num [aTest, Finset.card_univ, Fintype.card_fin]
  have hexp : Finset.univ.expect (fun j => (aTest j 1 - 1 / 2) ^ 2) = 1 / 4 := by
    rw [Finset.expect_eq_sum_div_card, Fin.sum_univ_two]
    norm_num [aTest, Finset.card_univ, Fintype.card_fin]
  have hsq : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  simp only [annotationSD]
  rw [hmean, hexp, hsq]
  exact Real.sqrt_sq (by positivity)

/-- The constant all-ones annotation has SD 0. -/
theorem sdTest_0 : annotationSD Finset.univ aTest 0 = 0 := by
  have hmean : Finset.univ.expect (fun k => aTest k 0) = 1 := by
    rw [Finset.expect_eq_sum_div_card, Fin.sum_univ_two]
    norm_num [aTest, Finset.card_univ, Fintype.card_fin]
  have hexp : Finset.univ.expect (fun j => (aTest j 0 - 1) ^ 2) = 0 := by
    rw [Finset.expect_eq_sum_div_card, Fin.sum_univ_two]
    norm_num [aTest, Finset.card_univ, Fintype.card_fin]
  simp only [annotationSD]
  rw [hmean, hexp, Real.sqrt_zero]

/-- Total heritability is the annotation expansion summed over both SNPs: both are 1. -/
theorem sumSTest : (∑ j ∈ Finset.univ, DTest.sigma2 j) = 1 ∧
    (∑ j ∈ Finset.univ, ∑ c, aTest j c * tauTest c) = 1 := by
  obtain ⟨_, _, hsumS, _, _, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  refine ⟨sumTest, ?_⟩
  rw [← hsumS]
  exact sumTest

/-- The standardized effect of the `(1, 0)` annotation is 1. -/
theorem effectTest_1 : standardizedEffect Finset.univ aTest tauTest 1 = 1 := by
  obtain ⟨_, _, _, hclosed, _, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have h := hclosed 1
  rw [sdTest_1, sumTest, cardTest, tauTest_1] at h
  norm_num at h
  exact h

/-- The standardized effect of the constant annotation is 0. -/
theorem effectTest_0 : standardizedEffect Finset.univ aTest tauTest 0 = 0 := by
  obtain ⟨_, _, _, hclosed, _, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have h := hclosed 0
  rw [sdTest_0] at h
  norm_num at h
  exact h

/-- One-SD shifts change the linear heritability by the standardized effect, here 1. -/
theorem oneSDTest (x : Fin 2 → ℝ) :
    (dotProduct tauTest (Function.update x 1 (x 1 + 1 / 2)) - dotProduct tauTest x) /
      (1 / 2) = 1 := by
  obtain ⟨_, _, _, _, honeSD, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have h := honeSD 1 x
  rw [sdTest_1, sumTest, cardTest, effectTest_1] at h
  exact h

/-- Rescaling annotation 1 by 2 (halving its coefficient) preserves SNP-0 variance 1. -/
theorem rescaleVarTest_0 :
    dotProduct (Function.update tauTest 1 (tauTest 1 / 2))
      (Function.update (aTest 0) 1 (2 * aTest 0 1)) = 1 := by
  obtain ⟨_, _, _, _, _, hresc, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨hvar, _⟩ := hresc 1 2 (by norm_num)
  have h : dotProduct (Function.update tauTest 1 (tauTest 1 / 2))
      (Function.update (aTest 0) 1 (2 * aTest 0 1)) = DTest.sigma2 0 := hvar 0
  rw [h]
  simp [DTest_sigma2, sigma2Test]

/-- The rescaled model has the same standardized effect 1 at annotation 1. -/
theorem rescaleEffectTest_1 :
    standardizedEffect Finset.univ (fun j => Function.update (aTest j) 1 (2 * aTest j 1))
      (Function.update tauTest 1 (tauTest 1 / 2)) 1 = 1 := by
  obtain ⟨_, _, _, _, _, hresc, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨_, heff⟩ := hresc 1 2 (by norm_num)
  have h : standardizedEffect Finset.univ
      (fun j => Function.update (aTest j) 1 (2 * aTest j 1))
      (Function.update tauTest 1 (tauTest 1 / 2)) 1 =
      standardizedEffect Finset.univ aTest tauTest 1 := heff 1
  rw [h, effectTest_1]

/-- Shifting annotation 1 by 3 with a compensating base coefficient preserves SNP-0 variance. -/
theorem shiftVarTest_0 :
    dotProduct (Function.update tauTest 0 (tauTest 0 - 3 * tauTest 1))
      (Function.update (aTest 0) 1 (aTest 0 1 + 3)) = 1 := by
  obtain ⟨_, _, _, _, _, _, hshift, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨hvar, _⟩ := hshift 1 0 (by simp) aTest_base_one 3
  have h : dotProduct (Function.update tauTest 0 (tauTest 0 - 3 * tauTest 1))
      (Function.update (aTest 0) 1 (aTest 0 1 + 3)) = DTest.sigma2 0 := hvar 0
  rw [h]
  simp [DTest_sigma2, sigma2Test]

/-- The shifted model has the same standardized effect 1 at annotation 1. -/
theorem shiftEffectTest_1 :
    standardizedEffect Finset.univ (fun j => Function.update (aTest j) 1 (aTest j 1 + 3))
      (Function.update tauTest 0 (tauTest 0 - 3 * tauTest 1)) 1 = 1 := by
  obtain ⟨_, _, _, _, _, _, hshift, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨_, heff⟩ := hshift 1 0 (by simp) aTest_base_one 3
  have h : standardizedEffect Finset.univ
      (fun j => Function.update (aTest j) 1 (aTest j 1 + 3))
      (Function.update tauTest 0 (tauTest 0 - 3 * tauTest 1)) 1 =
      standardizedEffect Finset.univ aTest tauTest 1 := heff 1
  rw [h, effectTest_1]

/-- The shifted model has the same standardized effect 0 at the base annotation. -/
theorem shiftEffectTest_0 :
    standardizedEffect Finset.univ (fun j => Function.update (aTest j) 1 (aTest j 1 + 3))
      (Function.update tauTest 0 (tauTest 0 - 3 * tauTest 1)) 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, hshift, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨_, heff⟩ := hshift 1 0 (by simp) aTest_base_one 3
  have h : standardizedEffect Finset.univ
      (fun j => Function.update (aTest j) 1 (aTest j 1 + 3))
      (Function.update tauTest 0 (tauTest 0 - 3 * tauTest 1)) 0 =
      standardizedEffect Finset.univ aTest tauTest 0 := heff 0
  rw [h, effectTest_0]

/-- Trait rescaling by 3 scales SNP-0 variance by 9. -/
theorem traitVarTest_0 :
    dotProduct (fun c => (3 : ℝ) ^ 2 * tauTest c) (aTest 0) = 9 := by
  obtain ⟨_, _, _, _, _, _, _, htrait, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨hvar, _⟩ := htrait 3 (by norm_num)
  have h : dotProduct (fun c => (3 : ℝ) ^ 2 * tauTest c) (aTest 0) =
      (3 : ℝ) ^ 2 * DTest.sigma2 0 := hvar 0
  rw [h]
  norm_num [DTest_sigma2, sigma2Test]

/-- Trait rescaling by 3 preserves the standardized effect 1 at annotation 1. -/
theorem traitEffectTest_1 :
    standardizedEffect Finset.univ aTest (fun c => (3 : ℝ) ^ 2 * tauTest c) 1 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, htrait, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  obtain ⟨_, heff⟩ := htrait 3 (by norm_num)
  have h : standardizedEffect Finset.univ aTest (fun c => (3 : ℝ) ^ 2 * tauTest c) 1 =
      standardizedEffect Finset.univ aTest tauTest 1 := heff 1
  rw [h, effectTest_1]

private theorem hXTest : LDScore.IsStandardized XTest := by
  intro k
  fin_cases k <;> constructor <;> norm_num [Fin.sum_univ_two, XTest]

private theorem ldCorrTest (j k : Fin 2) : LDScore.ldCorr XTest j k = 1 := by
  fin_cases j <;> fin_cases k <;> norm_num [LDScore.ldCorr, Fin.sum_univ_two, XTest]

private theorem annotLDScoreTest_0 :
    StratifiedLDScore.annotLDScore XTest aTest 0 0 = 2 := by
  norm_num [StratifiedLDScore.annotLDScore, Fin.sum_univ_two, ldCorrTest, aTest]

private theorem annotLDScoreTest_1 :
    StratifiedLDScore.annotLDScore XTest aTest 0 1 = 1 := by
  norm_num [StratifiedLDScore.annotLDScore, Fin.sum_univ_two, ldCorrTest, aTest]

/-- The expected chi-squared statistic at SNP 0 is 2. -/
theorem chiSqTest_0 : ∫ ω, DTest.chiSq XTest 0 ω ∂μTest = 2 := by
  obtain ⟨_, hchi, _, _, _, _, _, _, _⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have h := hchi XTest (by norm_num) hXTest (-1 / 2) (by norm_num [DTest_sigmaE2]) 0
  rw [Fin.sum_univ_two, annotLDScoreTest_0, annotLDScoreTest_1, tauTest_0,
    tauTest_1] at h
  norm_num at h
  exact h

/-- Heritability of SNP 0 alone is 1 on both sides. -/
theorem sumCTest : (∑ j ∈ ({0} : Finset (Fin 2)), DTest.sigma2 j) = 1 ∧
    (∑ j ∈ ({0} : Finset (Fin 2)), ∑ c, aTest j c * tauTest c) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hsumC⟩ := standardizedEffect_spec DTest aTest tauTest Finset.univ hσTest hcenteredTest hhTest
  have hL : (∑ j ∈ ({0} : Finset (Fin 2)), DTest.sigma2 j) = 1 := by
    norm_num [Finset.sum_singleton, DTest_sigma2, sigma2Test]
  refine ⟨hL, ?_⟩
  have h := hsumC {0}
  rw [← h]
  exact hL

end DomainsTest.Biology.StratifiedLDScoreStandardizedEffect
