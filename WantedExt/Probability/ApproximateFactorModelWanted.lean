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

/-- **Approximate factor model.**

On a probability space $(\Omega,\mu)$, let $r \in \mathbb{N}$ and let $X_{it}$ be given real-valued
observations indexed by $i,t \in \mathbb{N}$. Use zero-based indices: for positive sample sizes
$N,T$, the sampled observations have $i = 0, \dots, N-1$ and $t = 0, \dots, T-1$.

Observations $X_{it}$ follow an _approximate factor model_ with $r$ factors if there exist random
factors $F_t^0 \in \mathbb{R}^r$, nonrandom loadings $\lambda_i^0 \in \mathbb{R}^r$ and
idiosyncratic errors $e_{it}$ such that, almost surely for every $i,t$,

$$
X_{it} = \lambda_i^{0\prime} F_t^0 + e_{it},
$$

and Assumptions A–D below hold. In matrix form, almost surely for every positive $N,T$,
$X = F^0 \Lambda^{0\prime} + e$, where $X$ is $T \times N$, $F^0 = (F_0^0, \dots, F_{T-1}^0)'$ and
$\Lambda^0 = (\lambda_0^0, \dots, \lambda_{N-1}^0)'$. Vector norms are Euclidean. With the Frobenius
matrix norm $\|A\| = [\operatorname{tr}(A'A)]^{1/2}$, the assumptions are:

- (A) Each $F_t^0$ is almost everywhere strongly measurable, $E\|F_t^0\|^4 < \infty$, and
  $T^{-1}\sum_{t=0}^{T-1} F_t^0 F_t^{0\prime} \to \Sigma_F$ as $T \to \infty$ for some positive
  definite $\Sigma_F$. Here convergence of the factor covariance matrix means convergence in
  probability.
- (B) $\|\lambda_i^0\| \le \bar\lambda < \infty$ for some nonnegative real $\bar\lambda$ and every
  $i$, and $\|\Lambda^{0\prime}\Lambda^0 / N - D\| \to 0$ deterministically as $N \to \infty$ for
  some positive definite $D$.
- (C) there is a nonnegative real $M < \infty$, common to (C) and (D), such that for all positive
  $N$ and $T$: $E(e_{it}) = 0$ and $E|e_{it}|^8 \le M$ for every $i,t$;
  $E(e_s' e_t / N) = \gamma_N(s, t)$ defines $\gamma_N(s,t)$, with $|\gamma_N(s, s)| \le M$ for
  every $s$ and $T^{-1}\sum_{s=0}^{T-1}\sum_{t=0}^{T-1} |\gamma_N(s, t)| \le M$;
  $E(e_{it} e_{jt}) = \tau_{ij,t}$ defines $\tau_{ij,t}$, with $|\tau_{ij,t}| \le |\tau_{ij}|$ for
  some real array $\tau_{ij}$ and all $i,j,t$, and
  $N^{-1}\sum_{i=0}^{N-1}\sum_{j=0}^{N-1} |\tau_{ij}| \le M$;
  $(NT)^{-1}\sum_{i,j=0}^{N-1}\sum_{t,s=0}^{T-1} |E(e_{it} e_{js})| \le M$; and for every $(t, s)$,

$$
E\bigl|N^{-1/2}\sum_{i=0}^{N-1} [e_{is} e_{it} - E(e_{is} e_{it})]\bigr|^4 \le M.
$$

Each error, its absolute eighth power, every error product appearing in these expectations, and
every displayed centered-product fourth power is integrable.

- (D) for all positive $N,T$,

$$
E\Bigl(N^{-1}\sum_{i=0}^{N-1} \bigl\| T^{-1/2}\sum_{t=0}^{T-1} F_t^0 e_{it} \bigr\|^2\Bigr) \le M.
$$

The nonnegative random quantity inside this expectation is integrable.

Here $e_t = (e_{0t}, \dots, e_{N-1,t})'$.

The specified value is a proposition equivalent to the existence of these data; it does not assert
that every panel admits such data.

Source: J. Bai and S. Ng, "Determining the number of factors in approximate factor models",
Econometrica 70(1):191–221 (2002), Section 2, equations (3)–(4) and Assumptions A–D,
https://doi.org/10.1111/1468-0262.00273. -/
def_wanted IsApproximateFactorModel (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (X : ℕ → ℕ → Ω → ℝ) :
    {P : Prop // P ↔
      ∃ (d : FactorModelData Ω r) (sigmaF loadingLimit : Matrix (Fin r) (Fin r) ℝ)
        (loadingBound bound : ℝ) (tau : ℕ → ℕ → ℝ),
        FactorModelConditions μ X d sigmaF loadingLimit loadingBound bound tau}

end

end WantedExt.Probability.ApproximateFactorModelWanted
