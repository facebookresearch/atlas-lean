/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Covariance

/-! # Learning-rate trade-off in averaged adaptive Kalman encoding estimation -/

@[expose] public section

namespace WantedExt.Biology.AdaptiveKalmanLearningRateWanted

open Matrix MeasureTheory ProbabilityTheory Filter Topology

/-- Stationary posterior variance in an information eigenmode. -/
noncomputable def kappa (h s : ℝ) : ℝ :=
  (Real.sqrt (h ^ 2 * s ^ 2 + 4 * h * s) - h * s) / (2 * h)

/-- Steady-state estimation-error variance in an information eigenmode. -/
noncomputable def errorVariance (h s : ℝ) : ℝ :=
  1 / Real.sqrt (h ^ 2 + 4 * h / s)

/-- Mean-error contraction factor in an information eigenmode. -/
noncomputable def meanFactor (h s : ℝ) : ℝ :=
  kappa h s / (kappa h s + s)

/-- Observation matrix of the averaged model, with unit observation-noise covariance.
Its information matrix is `U * diagonal h * Uᵀ`. -/
noncomputable def averagedObservation {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => Real.sqrt (h i)) * Uᵀ

/-- Stationary posterior covariance of the averaged random-walk estimator. -/
noncomputable def posteriorCovariance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * diagonal (fun i => kappa (h i) s) * Uᵀ

/-- Predicted steady-state error covariance, distinct from posterior covariance. -/
noncomputable def steadyErrorCovariance {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * diagonal (fun i => errorVariance (h i) s) * Uᵀ

/-- Kalman estimation in the averaged model. The true encoding parameter is fixed;
only the estimator uses the random-walk prior with covariance `s • 1`.
The initial posterior covariance is stationary, with arbitrary initial mean. -/
noncomputable def averagedBelief {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → Cslib.MachineLearning.Sequence.KalmanFilter.Belief (Fin n)
  | 0 => ⟨μ₀, posteriorCovariance U h s⟩
  | t + 1 => Cslib.MachineLearning.Sequence.KalmanFilter.step 1 (s • 1)
      (averagedObservation U h) 1
      (toEuclideanLin (averagedObservation U h) ψ + z t)
      (averagedBelief U h s ψ μ₀ z t)

/-- Error relative to the fixed true parameter in the averaged encoding model. -/
noncomputable def encodingError {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (s : ℝ) (ψ μ₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ψ - (averagedBelief U h s ψ μ₀ z t).mean

/-- Learning-rate trade-off for adaptive estimation of a fixed linear neural encoding parameter.
The scalar model is `y_t = ψᵀ v_t + z_t`, with independent Gaussian noise of variance `Z > 0`.
For periodic regressors, the analysis replaces their time-varying information matrices by the
period average `H`. Here that approximation is specified as the equivalent observation model
`y_t = B ψ + z_t`, where `B = diagonal (sqrt ∘ h) * Uᵀ`, `Bᵀ B = H`, and `z_t` are independent
standard Gaussian vectors. The estimator uses identity dynamics and process covariance `s I`.
Its posterior covariance is initialized at the stationary solution; the initial mean is arbitrary.
Thus the exact expectations below concern this averaged stationary estimator. They do not assert
exact constant-coefficient dynamics for the original periodic filter.

The actual error covariance tends to `U diag(1 / sqrt(h_i² + 4 h_i / s)) Uᵀ`, whose eigenvalues
strictly increase with the positive learning rate. Mean errors contract with factors
`κ_i / (κ_i + s) = 1 - (sqrt(h_i² s² + 4 h_i s) - h_i s) / 2`, strictly decreasing in `s`.
The smallest information eigenvalue gives the largest factor and the sharp Euclidean norm rate.
For `V > 0` and `V⁻² > h₀²`, the largest rate satisfying the error-covariance spectral-norm bound
is `4 h₀ / (V⁻² - h₀²)`. For `0 < E < 1`, `C > 0` and `Δ > 0`, the smallest rate with
`meanFactor h₀ s ^ (C / Δ) ≤ E` is `(1 - q)² / (h₀ q)`, where `q = E ^ (Δ / C)`.
Real powers express the analysis's interpolated sampling horizon; at integer `C / Δ` this is
also the sharp worst-case relative mean-error bound. Dimension and period are positive.

Source: H. Hsieh and M. M. Shanechi, "Optimizing the learning rate for adaptive estimation of
neural encoding models", PLoS Computational Biology 14 (2018), e1006168, Methods, equations
(1)–(9), Theorems 1–2, https://doi.org/10.1371/journal.pcbi.1006168. -/
public theorem_wanted adaptiveKalman_learningRate_tradeoff
    (n : ℕ) [NeZero n] (T : ℕ) (hT : 0 < T) (Z : ℝ) (hZ : 0 < Z)
    (v : ℕ → Fin n → ℝ) (hv : Function.Periodic v T)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1)
    (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i) (horder : Monotone h)
    (haverage : (T : ℝ)⁻¹ • (∑ t ∈ Finset.range T,
      (Z⁻¹ • vecMulVec (v (t + 1)) (v (t + 1)))) = U * diagonal h * Uᵀ)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hz : ∀ t, Measurable (z t))
    (hind : iIndepFun z P) (hlaw : ∀ t, P.map (z t) = multivariateGaussian 0 1)
    (ψ μ₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ s : ℝ, 0 < s →
      let g := fun t ω => encodingError U h s ψ μ₀ (fun k => z k ω) t
      let A := U * diagonal (fun i => meanFactor (h i) s) * Uᵀ
      (Tendsto (fun t => (fun i j => covariance (fun ω => g t ω i)
        (fun ω => g t ω j) P : Matrix (Fin n) (Fin n) ℝ))
        atTop (𝓝 (steadyErrorCovariance U h s))) ∧
      (∀ i, StrictMonoOn (errorVariance (h i)) (Set.Ioi 0)) ∧
      (∀ t, (∫ ω, g (t + 1) ω ∂P) = toEuclideanLin A (∫ ω, g t ω ∂P)) ∧
      (∀ i, meanFactor (h i) s =
        1 - (Real.sqrt ((h i) ^ 2 * s ^ 2 + 4 * h i * s) - h i * s) / 2) ∧
      (∀ i, 0 < meanFactor (h i) s ∧ meanFactor (h i) s < 1) ∧
      (∀ i, StrictAntiOn (meanFactor (h i)) (Set.Ioi 0)) ∧
      (∀ i, meanFactor (h i) s ≤ meanFactor (h 0) s) ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ = meanFactor (h 0) s ∧
      (∀ t, ‖∫ ω, g t ω ∂P‖ ≤ meanFactor (h 0) s ^ t * ‖ψ - μ₀‖) ∧
      (∀ V : ℝ, 0 < V → (V⁻¹) ^ 2 > (h 0) ^ 2 →
        let sV := 4 * h 0 / ((V⁻¹) ^ 2 - (h 0) ^ 2)
        0 < sV ∧ ∀ s' : ℝ, 0 < s' →
          (‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (steadyErrorCovariance U h s')‖ ≤ V ↔ s' ≤ sV)) ∧
      (∀ E C Δ : ℝ, 0 < E → E < 1 → 0 < C → 0 < Δ →
        let q := E ^ (Δ / C)
        let sE := (1 - q) ^ 2 / (h 0 * q)
        0 < sE ∧ meanFactor (h 0) sE ^ (C / Δ) = E ∧
          ∀ s' : ℝ, 0 < s' →
            (meanFactor (h 0) s' ^ (C / Δ) ≤ E ↔ sE ≤ s'))

end WantedExt.Biology.AdaptiveKalmanLearningRateWanted
