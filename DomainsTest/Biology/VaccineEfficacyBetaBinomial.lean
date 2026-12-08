/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.VaccineEfficacyBetaBinomial

/-!
# Tests for the beta-binomial posterior for vaccine efficacy

Concrete instance with `rv = 1`, `rp = 2`, `Tv = Tp = 1` (so `r = 1`,
`VE = 0.5`, `θ = 1 / 3`), uniform `Beta(1, 1)` prior, `n = 2` total cases and
`x = 1` vaccine-arm cases (posterior `Beta(2, 2)`), on the product of two Poisson
laws. Checks the success probability value, the inverse identity at `0.5`, and
the main theorem's conclusions on this non-degenerate instance: `r`, `VE`, `θ`,
the conditional binomial law, strict antitonicity, bijectivity, the posterior
`Beta(2, 2)`, its efficacy image, the tail identity at `v₀ = 0`, quantile
existence at `p = 1 / 2`, and the CDF correspondence at `p = q = 1 / 2`.
-/

namespace DomainsTest.Biology.VaccineEfficacyBetaBinomial

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.VaccineEfficacyBetaBinomialWanted
open Domains.Biology.Epidemiology.VaccineEfficacy
open Cslib.MachineLearning.Bayesian

noncomputable def testMeasure : Measure (ℕ × ℕ) :=
  (poissonMeasure (Real.toNNReal (1 * 1))).prod
    (poissonMeasure (Real.toNNReal (2 * 1)))

theorem test_hasLaw_fst : HasLaw Prod.fst
    (poissonMeasure (Real.toNNReal (1 * 1))) testMeasure :=
  ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
theorem test_hasLaw_snd : HasLaw Prod.snd
    (poissonMeasure (Real.toNNReal (2 * 1))) testMeasure :=
  ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
theorem test_indep : IndepFun Prod.fst Prod.snd testMeasure :=
  indepFun_prod measurable_id measurable_id

instance : IsProbabilityMeasure testMeasure := by
  unfold testMeasure
  infer_instance
instance : IsProbabilityMeasure (betaMeasure (1 : ℝ) (1 : ℝ)) :=
  isProbabilityMeasureBeta one_pos one_pos

theorem test_theta_value :
    binomialProbability (1 / 1) (vaccineEfficacy 1 2) = 1 / 3 := by
  unfold binomialProbability vaccineEfficacy
  norm_num
theorem test_inverse_value :
    efficacyOfBinomialProbability 1 (binomialProbability 1 0.5) = 0.5 := by
  unfold binomialProbability efficacyOfBinomialProbability
  norm_num

private theorem main_result :
    haveI := isProbabilityMeasureBeta (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
    let r := (1 : ℝ) / 1
    let VE := vaccineEfficacy 1 2
    let θ := binomialProbability r VE
    let πθ := ((binomialKernel 2)†(betaMeasure (1 : ℝ) (1 : ℝ))) 1
    let πVE := Measure.map (efficacyOfBinomialProbability r) πθ
    0 < r ∧ VE < 1 ∧ θ ∈ Ioo 0 1 ∧
    θ = (1 * 1) / (1 * 1 + 2 * 1) ∧
    HasLaw Prod.fst (binomialKernel 2 θ) (cond testMeasure {ω | Prod.fst ω + Prod.snd ω = 2}) ∧
    StrictAntiOn (binomialProbability r) (Iio 1) ∧
    BijOn (binomialProbability r) (Iio 1) (Ioo 0 1) ∧
    StrictAntiOn (efficacyOfBinomialProbability r) (Ioo 0 1) ∧
    (∀ v : ℝ, v < 1 →
      efficacyOfBinomialProbability r (binomialProbability r v) = v) ∧
    (∀ t : ℝ, t ∈ Ioo 0 1 →
      efficacyOfBinomialProbability r t < 1 ∧
      binomialProbability r (efficacyOfBinomialProbability r t) = t) ∧
    πθ = betaMeasure ((1 : ℝ) + (1 : ℕ)) ((1 : ℝ) + (2 - 1 : ℕ)) ∧
    πVE = Measure.map (efficacyOfBinomialProbability r)
      (betaMeasure ((1 : ℝ) + (1 : ℕ)) ((1 : ℝ) + (2 - 1 : ℕ))) ∧
    (∀ v₀ : ℝ, v₀ < 1 → πVE (Ioi v₀) = πθ (Iio (binomialProbability r v₀))) ∧
    (∀ p : ℝ, p ∈ Ioo 0 1 → ∃! q : ℝ, q ∈ Ioo 0 1 ∧ cdf πθ q = 1 - p) ∧
    (∀ p q : ℝ, p ∈ Ioo 0 1 → q ∈ Ioo 0 1 →
      (cdf πθ q = 1 - p ↔ cdf πVE (efficacyOfBinomialProbability r q) = p)) :=
  vaccine_efficacy_beta_binomial_posterior testMeasure Prod.fst Prod.snd
    1 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    measurable_fst measurable_snd test_hasLaw_fst test_hasLaw_snd test_indep
    (by norm_num) (by norm_num) 2 1 (by norm_num)

theorem test_posterior :
    ((binomialKernel 2)†(betaMeasure 1 1)) 1 = betaMeasure 2 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPost, -, -, -, -⟩ := main_result
  rw [hPost]
  congr 1 <;> norm_num
theorem test_cond_law :
    HasLaw Prod.fst (binomialKernel 2 (1 / 3))
      (cond testMeasure {ω | ω.1 + ω.2 = 2}) := by
  obtain ⟨-, -, -, -, hHasLaw, -, -, -, -, -, -, -, -, -, -⟩ := main_result
  rw [test_theta_value] at hHasLaw
  exact hHasLaw
theorem test_tail_zero :
    Measure.map (efficacyOfBinomialProbability 1) (betaMeasure 2 2) (Ioi 0)
      = betaMeasure 2 2 (Iio (binomialProbability 1 0)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPost, -, hTail, -, -⟩ := main_result
  have h0 := hTail 0 (by norm_num)
  rw [hPost] at h0
  norm_num at h0
  exact h0
theorem test_efficacy_image :
    Measure.map (efficacyOfBinomialProbability 1) (((binomialKernel 2)†(betaMeasure 1 1)) 1)
      = Measure.map (efficacyOfBinomialProbability 1) (betaMeasure 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hMap, -, -, -⟩ := main_result
  norm_num at hMap
  exact hMap
theorem test_quantile_half : ∃! q : ℝ,
    q ∈ Ioo 0 1 ∧ cdf (((binomialKernel 2)†(betaMeasure 1 1)) 1) q = 1 - 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hQuant, -⟩ := main_result
  exact hQuant (1 / 2) ⟨by norm_num, by norm_num⟩
theorem test_cdf_corr_half :
    (cdf (((binomialKernel 2)†(betaMeasure 1 1)) 1) (1 / 2) = 1 - 1 / 2 ↔
      cdf (Measure.map (efficacyOfBinomialProbability 1)
        (((binomialKernel 2)†(betaMeasure 1 1)) 1))
        (efficacyOfBinomialProbability 1 (1 / 2)) = 1 / 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCdfCorr⟩ := main_result
  have h := hCdfCorr (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [div_one] at h
  exact h
theorem test_main_conclusions :
    let r := (1 : ℝ) / 1
    let VE := vaccineEfficacy 1 2
    let θ := binomialProbability r VE
    0 < r ∧ VE < 1 ∧ θ ∈ Ioo 0 1 ∧ θ = 1 / 3 ∧
    StrictAntiOn (binomialProbability r) (Iio 1) ∧
    BijOn (binomialProbability r) (Iio 1) (Ioo 0 1) := by
  obtain ⟨hr, hVE, hθmem, hθeq, -, hStrict1, hBij, -, -, -, -, -, -, -, -⟩ := main_result
  refine ⟨hr, hVE, hθmem, ?_, hStrict1, hBij⟩
  rw [hθeq]
  norm_num

end DomainsTest.Biology.VaccineEfficacyBetaBinomial
