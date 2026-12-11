/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

/-! # Reliability matrix for phylogenetic generalized least squares -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace WantedExt.Biology.ReliabilityMatrixWanted

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

/-- In a regression across finitely many species, the true design, predictor measurement error,
residual and response measurement error are independent centred Gaussian random quantities with
arbitrary covariance matrices. The observed GLS estimator `β̂` has conditional mean `K β` given
the observed design `D_o = D_t + U`, where `K` is the reliability matrix
`K = I - (D_oᵀ V⁻¹ D_o)⁻¹ D_oᵀ V⁻¹ vec⁻¹(V_u V_o⁻¹ vec D_o)`, with `V = V_t + V_e` the total
response covariance and `V_o = V_d + V_u` the observed-design covariance. The corrected
estimator `K⁻¹ β̂` has conditional mean `β` at almost every observed design for which `K` is
invertible.

`Matrix.vec` stacks columns, indexed by predictor–species pairs; the map sending a vector `v`
to the matrix with entries `v (j, i)` is its inverse. The model requires nonsingular total
response and observed-design covariances, and an almost surely nonsingular observed GLS Gram
matrix. Integrability of the naive estimator, and of the corrected estimator for the refinement,
is explicit because the inverses are random and Bochner conditional expectation requires it.
No diagonal covariance or independence between species or between predictors is assumed.

Sources: T. F. Hansen and K. Bartoszek, "Interpreting the evolutionary regression: the interplay
between observational and biological errors in phylogenetic comparative studies", Systematic
Biology 61 (2012), 413–425, https://doi.org/10.1093/sysbio/syr122;
K. Bartoszek, "Multivariate Aspects of Phylogenetic Comparative Methods", Section 3.1,
eqs. (3.1)–(3.2),
https://doi.org/10.48550/arXiv.2412.09325. -/
public theorem_wanted reliabilityMatrix_conditionalMean {Ω : Type*} [MeasurableSpace Ω]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin p → ℝ)
    (D_t U : Ω → Matrix (Fin n) (Fin p) ℝ) (r_t e_y : Ω → Fin n → ℝ)
    (V_t V_e : Matrix (Fin n) (Fin n) ℝ)
    (V_d V_u : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ)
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
      (fun ω => Matrix.vec (U ω)) = V_u)
    (hCovr : crossCovariance μ r_t r_t = V_t)
    (hCove : crossCovariance μ e_y e_y = V_e)
    (hDesignError : IndepFun D_t U μ)
    (hResponseErrors : IndepFun r_t e_y μ)
    (hDesignResponse : IndepFun (fun ω => (D_t ω, U ω)) (fun ω => (r_t ω, e_y ω)) μ)
    (hV : IsUnit (V_t + V_e).det) (hVo : IsUnit (V_d + V_u).det) :
    let Y_t := fun ω => D_t ω *ᵥ β + r_t ω
    let Y_o := fun ω => Y_t ω + e_y ω
    let D_o := fun ω => D_t ω + U ω
    let V := V_t + V_e
    let V_o := V_d + V_u
    let A := fun ω => ((D_o ω)ᵀ * V⁻¹ * D_o ω)⁻¹ * (D_o ω)ᵀ * V⁻¹
    let β_hat := fun ω => A ω *ᵥ Y_o ω
    let K : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω =>
      1 - A ω * Matrix.of (fun i j => ((V_u * V_o⁻¹) *ᵥ Matrix.vec (D_o ω)) (j, i))
    let corrected := fun ω => (K ω)⁻¹ *ᵥ β_hat ω
    let mD := MeasurableSpace.comap D_o inferInstance
    ∀ (hGram : ∀ᵐ ω ∂μ, IsUnit ((D_o ω)ᵀ * V⁻¹ * D_o ω).det)
      (hIntegrable : Integrable β_hat μ),
      (condExp mD μ β_hat =ᵐ[μ] fun ω => K ω *ᵥ β) ∧
      (∀ (hCorrectedIntegrable : Integrable corrected μ),
        ∀ᵐ ω ∂μ, IsUnit (K ω).det → condExp mD μ corrected ω = β)

end WantedExt.Biology.ReliabilityMatrixWanted
