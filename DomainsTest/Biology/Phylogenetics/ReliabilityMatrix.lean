/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ReliabilityMatrix

/-!
# Tests for the reliability matrix of phylogenetic GLS

These tests apply
`WantedExt.Biology.ReliabilityMatrixWanted.reliabilityMatrix_conditionalMean` to the model
without measurement error in the predictors: when the design-error covariance $V_u$ is zero, the
reliability matrix is the identity, so the observed GLS estimator has conditional mean $\beta$
given the observed design, and so does the corrected estimator.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace DomainsTest.Biology.Phylogenetics.ReliabilityMatrix

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
open WantedExt.Biology.ReliabilityMatrixWanted

/-- With no measurement error in the predictors, the observed GLS estimator is conditionally
unbiased given the observed design. -/
theorem condExp_observed_gls_eq_of_designErrorCov_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin p → ℝ)
    (D_t U : Ω → Matrix (Fin n) (Fin p) ℝ) (r_t e_y : Ω → Fin n → ℝ)
    (V_t V_e : Matrix (Fin n) (Fin n) ℝ)
    (V_d : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ)
    (hD : Measurable D_t) (hU : Measurable U)
    (hr : Measurable r_t) (he : Measurable e_y)
    (hGaussianD : HasGaussianLaw (fun ω => Matrix.vec (D_t ω)) μ)
    (hGaussianU : HasGaussianLaw (fun ω => Matrix.vec (U ω)) μ)
    (hGaussianr : HasGaussianLaw r_t μ) (hGaussiane : HasGaussianLaw e_y μ)
    (hMeanD : vectorMean μ (fun ω => Matrix.vec (D_t ω)) = 0)
    (hMeanU : vectorMean μ (fun ω => Matrix.vec (U ω)) = 0)
    (hMeanr : vectorMean μ r_t = 0) (hMeane : vectorMean μ e_y = 0)
    (hCovD : crossCovariance μ (fun ω => Matrix.vec (D_t ω))
      (fun ω => Matrix.vec (D_t ω)) = V_d)
    (hCovU : crossCovariance μ (fun ω => Matrix.vec (U ω))
      (fun ω => Matrix.vec (U ω)) = 0)
    (hCovr : crossCovariance μ r_t r_t = V_t)
    (hCove : crossCovariance μ e_y e_y = V_e)
    (hDesignError : IndepFun D_t U μ)
    (hResponseErrors : IndepFun r_t e_y μ)
    (hDesignResponse : IndepFun (fun ω => (D_t ω, U ω)) (fun ω => (r_t ω, e_y ω)) μ)
    (hV : IsUnit (V_t + V_e).det) (hVd : IsUnit V_d.det)
    (hGram : ∀ᵐ ω ∂μ, IsUnit ((D_t ω + U ω)ᵀ * (V_t + V_e)⁻¹ * (D_t ω + U ω)).det)
    (hIntegrable : Integrable (fun ω => (((D_t ω + U ω)ᵀ * (V_t + V_e)⁻¹ * (D_t ω + U ω))⁻¹ *
      (D_t ω + U ω)ᵀ * (V_t + V_e)⁻¹) *ᵥ (D_t ω *ᵥ β + r_t ω + e_y ω)) μ) :
    condExp (MeasurableSpace.comap (fun ω => D_t ω + U ω) inferInstance) μ
        (fun ω => (((D_t ω + U ω)ᵀ * (V_t + V_e)⁻¹ * (D_t ω + U ω))⁻¹ *
          (D_t ω + U ω)ᵀ * (V_t + V_e)⁻¹) *ᵥ (D_t ω *ᵥ β + r_t ω + e_y ω)) =ᵐ[μ]
      fun _ => β := by
  have hVo : IsUnit (V_d + 0).det := by rwa [add_zero]
  have h := (reliabilityMatrix_conditionalMean n p hn hp μ β D_t U r_t e_y V_t V_e V_d 0 hD hU
    hr he hGaussianD hGaussianU hGaussianr hGaussiane hMeanD hMeanU hMeanr hMeane hCovD hCovU
    hCovr hCove hDesignError hResponseErrors hDesignResponse hV hVo hGram hIntegrable).1
  have h0 : (Matrix.of fun (_ : Fin n) (_ : Fin p) => (0 : ℝ)) = 0 := rfl
  filter_upwards [h] with ω hω
  rw [hω]
  simp [h0]

end DomainsTest.Biology.Phylogenetics.ReliabilityMatrix
