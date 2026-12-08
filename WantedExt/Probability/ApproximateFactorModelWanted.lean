/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology Matrix Matrix.Norms.Frobenius

namespace WantedExt.Probability.ApproximateFactorModelWanted

noncomputable section

structure FactorModelData (Ω : Type*) (r : ℕ) where
  factor : ℕ → Ω → EuclideanSpace ℝ (Fin r)
  loading : ℕ → EuclideanSpace ℝ (Fin r)
  error : ℕ → ℕ → Ω → ℝ

def factorMatrix {Ω : Type*} {r : ℕ} (d : FactorModelData Ω r) (T : ℕ) (ω : Ω) :
    Matrix (Fin T) (Fin r) ℝ :=
  fun t k => d.factor t ω k

def loadingMatrix {Ω : Type*} {r : ℕ} (d : FactorModelData Ω r) (N : ℕ) :
    Matrix (Fin N) (Fin r) ℝ :=
  fun i k => d.loading i k

def observationMatrix {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ)
    (N T : ℕ) (ω : Ω) : Matrix (Fin T) (Fin N) ℝ :=
  fun t i => X i t ω

def errorMatrix {Ω : Type*} {r : ℕ} (d : FactorModelData Ω r)
    (N T : ℕ) (ω : Ω) : Matrix (Fin T) (Fin N) ℝ :=
  fun t i => d.error i t ω

def temporalCovariance {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) (d : FactorModelData Ω r) (N s t : ℕ) : ℝ :=
  ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, d.error i s ω * d.error i t ω ∂μ

def spatialCovariance {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) (d : FactorModelData Ω r) (i j t : ℕ) : ℝ :=
  ∫ ω, d.error i t ω * d.error j t ω ∂μ

def centeredErrorProduct {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) (d : FactorModelData Ω r) (N s t : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N,
    (d.error i s ω * d.error i t ω - ∫ η, d.error i s η * d.error i t η ∂μ)

def factorErrorEnergy {Ω : Type*} {r : ℕ} (d : FactorModelData Ω r)
    (N T : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ‖(Real.sqrt (T : ℝ))⁻¹ • (∑ t : Fin T, d.error i t ω • d.factor t ω)‖ ^ 2

structure FactorModelConditions {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (d : FactorModelData Ω r)
    (sigmaF loadingLimit : Matrix (Fin r) (Fin r) ℝ)
    (loadingBound bound : ℝ) (tau : ℕ → ℕ → ℝ) : Prop where
  model_equation : ∀ (i t : ℕ), ∀ᵐ ω ∂μ,
    X i t ω = (∑ k : Fin r, d.loading i k * d.factor t ω k) + d.error i t ω
  matrix_equation : ∀ (N T : ℕ), 0 < N → 0 < T → ∀ᵐ ω ∂μ,
    observationMatrix X N T ω = factorMatrix d T ω * (loadingMatrix d N)ᵀ +
      errorMatrix d N T ω
  factor_measurable : ∀ (t : ℕ), AEStronglyMeasurable (d.factor t) μ
  factor_fourth_moment : ∀ (t : ℕ), Integrable (fun ω => ‖d.factor t ω‖ ^ 4) μ
  factor_limit_posDef : sigmaF.PosDef
  factor_limit : TendstoInMeasure μ
    (fun (T : ℕ) ω => (T : ℝ)⁻¹ • ((factorMatrix d T ω)ᵀ * factorMatrix d T ω))
    atTop (fun _ => sigmaF)
  loading_bound_nonneg : 0 ≤ loadingBound
  loading_bound : ∀ (i : ℕ), ‖d.loading i‖ ≤ loadingBound
  loading_limit_posDef : loadingLimit.PosDef
  loading_limit : Tendsto
    (fun (N : ℕ) => ‖(N : ℝ)⁻¹ • ((loadingMatrix d N)ᵀ * loadingMatrix d N) -
      loadingLimit‖) atTop (𝓝 0)
  bound_nonneg : 0 ≤ bound
  error_integrable : ∀ (i t : ℕ), Integrable (d.error i t) μ
  error_mean : ∀ (i t : ℕ), (∫ ω, d.error i t ω ∂μ) = 0
  error_eighth_integrable : ∀ (i t : ℕ), Integrable (fun ω => |d.error i t ω| ^ 8) μ
  error_eighth_moment : ∀ (i t : ℕ), (∫ ω, |d.error i t ω| ^ 8 ∂μ) ≤ bound
  error_products_integrable : ∀ (i j s t : ℕ),
    Integrable (fun ω => d.error i t ω * d.error j s ω) μ
  temporal_diagonal_bound : ∀ (N : ℕ), 0 < N → ∀ (s : ℕ),
    |temporalCovariance μ d N s s| ≤ bound
  temporal_sum_bound : ∀ (N T : ℕ), 0 < N → 0 < T →
    (T : ℝ)⁻¹ *
      (∑ s : Fin T, ∑ t : Fin T, |temporalCovariance μ d N s t|) ≤ bound
  spatial_envelope : ∀ (i j t : ℕ), |spatialCovariance μ d i j t| ≤ |tau i j|
  spatial_sum_bound : ∀ (N : ℕ), 0 < N →
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, |tau i j|) ≤ bound
  joint_covariance_bound : ∀ (N T : ℕ), 0 < N → 0 < T →
    ((N : ℝ) * (T : ℝ))⁻¹ *
      (∑ i : Fin N, ∑ j : Fin N, ∑ t : Fin T, ∑ s : Fin T,
        |∫ ω, d.error i t ω * d.error j s ω ∂μ|) ≤ bound
  centered_product_integrable : ∀ (N : ℕ), 0 < N → ∀ (s t : ℕ),
    Integrable (fun ω => |centeredErrorProduct μ d N s t ω| ^ 4) μ
  centered_product_bound : ∀ (N : ℕ), 0 < N → ∀ (s t : ℕ),
    (∫ ω, |centeredErrorProduct μ d N s t ω| ^ 4 ∂μ) ≤ bound
  interaction_integrable : ∀ (N T : ℕ), 0 < N → 0 < T →
    Integrable (factorErrorEnergy d N T) μ
  interaction_bound : ∀ (N T : ℕ), 0 < N → 0 < T →
    (∫ ω, factorErrorEnergy d N T ω ∂μ) ≤ bound

/-- Whether the given observations `X` follow an approximate factor model with `r` factors:
there exist random factors and errors, deterministic loadings, positive definite limiting
matrices, a finite loading bound, a common finite moment bound and a spatial covariance
envelope satisfying the model identities and Assumptions A–D.

Source: J. Bai and S. Ng, "Determining the number of factors in approximate factor models",
Econometrica 70(1):191–221 (2002), Section 2, equations (3)–(4) and Assumptions A–D,
https://doi.org/10.1111/1468-0262.00273.

The wanted value is a proposition constrained by an equivalence to the defining conditions,
not a witness that `X` admits a model. This subtype specifies the predicate without supplying
a body to the wanted declaration. Limiting matrices, bounds and the spatial envelope are
existentially quantified; temporal and time-dependent spatial covariances are expectations.

Indices start at zero; `Fin N` and `Fin T` select the first `N` and `T` entries. All finite-sample
bounds use positive sample sizes and one finite nonnegative bound. Identities hold almost
surely on the probability space `μ`. Vector norms are Euclidean and matrix norms are Frobenius.
The source does not specify the mode of random factor covariance convergence; convergence in
probability is the interpretation chosen here. Loading covariance convergence is deterministic.
Measurability and integrability are explicit to give all expectations their usual meaning. -/
def_wanted IsApproximateFactorModel (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (X : ℕ → ℕ → Ω → ℝ) :
    {P : Prop // P ↔
      ∃ (d : FactorModelData Ω r) (sigmaF loadingLimit : Matrix (Fin r) (Fin r) ℝ)
        (loadingBound bound : ℝ) (tau : ℕ → ℕ → ℝ),
        FactorModelConditions μ X d sigmaF loadingLimit loadingBound bound tau}

end

end WantedExt.Probability.ApproximateFactorModelWanted
