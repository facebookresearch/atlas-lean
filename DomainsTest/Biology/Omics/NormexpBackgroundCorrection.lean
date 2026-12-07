/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.NormexpBackgroundCorrection
import MathlibExt.Probability.Distributions.GaussianCdf

/-! # Tests for `Domains.Biology.Omics.NormexpBackgroundCorrection` -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio)
open Domains.Biology.Omics.NormexpBackgroundCorrection

namespace DomainsTest.NormexpBackgroundCorrection

/-! ### Non-vacuity: the coordinates of a product law

On `ℝ × ℝ` with the product of the Gaussian law with mean `μ` and variance `σ ^ 2` and the
exponential law with rate `α⁻¹`, the two coordinates are independent and have these laws, so
every hypothesis of `normexp_convolution_density_posterior_mean` holds. -/

variable {μ σ α : ℝ}

/-- The product of the background law and the signal law. -/
noncomputable def model (μ σ α : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal μ (σ ^ 2).toNNReal).prod (expMeasure α⁻¹)

theorem isProbabilityMeasure_model (hα : 0 < α) : IsProbabilityMeasure (model μ σ α) := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hα)
  unfold model
  infer_instance

theorem hasLaw_fst (hα : 0 < α) :
    HasLaw Prod.fst (gaussianReal μ (σ ^ 2).toNNReal) (model μ σ α) := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hα)
  exact ⟨measurable_fst.aemeasurable, by rw [model, Measure.map_fst_prod, measure_univ, one_smul]⟩

theorem hasLaw_snd (hα : 0 < α) : HasLaw Prod.snd (expMeasure α⁻¹) (model μ σ α) := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hα)
  exact ⟨measurable_snd.aemeasurable, by rw [model, Measure.map_snd_prod, measure_univ, one_smul]⟩

theorem indepFun_fst_snd (hα : 0 < α) : IndepFun Prod.fst Prod.snd (model μ σ α) := by
  have := isProbabilityMeasure_model (μ := μ) (σ := σ) hα
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_fst hα) (hasLaw_snd hα)).2 HasLaw.id

/-- For `σ > 0` and `α > 0`, the law of the sum of the coordinates under the product law is
Lebesgue measure with the marginal density. -/
theorem hasLaw_add_model (hσ : 0 < σ) (hα : 0 < α) :
    HasLaw (Prod.fst + Prod.snd) (volume.withDensity fun x ↦ ENNReal.ofReal
        (1 / α * Real.exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
          cdf (gaussianReal 0 1) ((x - μ - σ ^ 2 / α) / σ))) (model μ σ α) := by
  have := isProbabilityMeasure_model (μ := μ) (σ := σ) hα
  exact (normexp_convolution_density_posterior_mean hσ hα measurable_fst measurable_snd
    (hasLaw_fst hα) (hasLaw_snd hα) (indepFun_fst_snd hα)).2.1

/-! ### Consequences -/

/-- For `σ > 0` and `α > 0`, the marginal density of the observation integrates to `1`. -/
theorem lintegral_marginal_density (hσ : 0 < σ) (hα : 0 < α) :
    ∫⁻ x, ENNReal.ofReal (1 / α * Real.exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
      cdf (gaussianReal 0 1) ((x - μ - σ ^ 2 / α) / σ)) = 1 := by
  have := isProbabilityMeasure_model (μ := μ) (σ := σ) hα
  have h := (hasLaw_add_model (μ := μ) hσ hα).map_eq
  have h1 : (model μ σ α).map (Prod.fst + Prod.snd) univ = 1 := by
    rw [Measure.map_apply (measurable_fst.add measurable_snd) MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  exact h1

/-- The corrected intensity at an observation with `m(x) = x - μ - σ ^ 2 / α = 0`, that is at
`x = μ + σ ^ 2 / α`, is `2 * σ * φ 0`, since `Φ 0 = 1 / 2`. -/
theorem correctedIntensity_of_location_eq_zero (μ σ α : ℝ) :
    (μ + σ ^ 2 / α) - μ - σ ^ 2 / α +
        σ * inverseMillsRatio (((μ + σ ^ 2 / α) - μ - σ ^ 2 / α) / σ) =
      2 * σ * gaussianPDFReal 0 1 0 := by
  have h0 : (μ + σ ^ 2 / α) - μ - σ ^ 2 / α = 0 := by ring
  rw [h0, zero_div, inverseMillsRatio, cdf_gaussianReal_zero]
  ring

open MathlibExt.Probability MathlibExt.Probability.NormalExponential in
/-- At the mean of the independent coordinate sum, the actual cumulant gives the closed-form
approximation at zero tilt. -/
example : secondOrderTilt (cgf (Prod.fst + Prod.snd) (model 0 1 1)) 0 1 =
    densityApprox 0 1 1 1 := by
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have := isProbabilityMeasure_model (μ := 0) (σ := 1) hα
  have h := (normexp_saddlepoint (μ := 0) (σ := 1) hα hα measurable_fst measurable_snd
    (hasLaw_fst (μ := 0) (σ := 1) hα) (hasLaw_snd hα) (indepFun_fst_snd hα) 1).2
  have ht : saddlepoint 0 1 1 1 = 0 := by
    norm_num [saddlepoint]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), sub_self]
  simpa only [one_pow, ht] using h

end DomainsTest.NormexpBackgroundCorrection
