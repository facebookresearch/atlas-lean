/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace WantedExt.Biology.InnovationWhitenessWanted

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- **Innovation whiteness test for sub-network switches.** For deterministic regressors `H`,
fixed sub-network parameters `θ`, and mutually independent Gaussian observation noises with
positive definite covariance `R`, suppose `σ` is constant throughout the inclusive window
`[t₀, t₁]`. Restart the constant-parameter Kalman filter just before `t₀` with a measurable
estimate having law `N(θ (σ t₀), P₀)`, with `P₀` positive semidefinite, independent of the
entire subsequent noise sequence. The parameter is fixed; the restart estimate is random.

`b k` is the belief before observation `t₀ + k`, using the existing `predictedBelief` with
identity dynamics and zero process noise, hence the existing `update` and `gain`. The history
API takes the transpose of the observation-by-state regressor. Normalization uses the inverse
of the positive matrix square root, `(CFC.sqrt S)⁻¹ = S⁻¹/²`.

The normalized innovations are independent `N(0, I_m)` vectors, and their summed squared
Euclidean norms have chi-square law with `m * (t₁ - t₀ + 1)` degrees of freedom. The detector
declares a switch when this sum exceeds `chiSquareCriticalValue (m * N) α`, the upper-tail
`α` critical value (confidence `1 - α`); under the hypotheses this event has probability `α`.
Positive observation dimension and a nonempty window exclude the zero-degree case, for which
`chiSquareMeasure 0` is the zero measure. No assumption on regressors depending on observations
is covered, and the converse under an output-changing switch is a separate remark.

Sources: J. Xiong and T. Zhou, "A Kalman-filter based approach to identification of time-varying
gene regulatory networks", PLoS ONE 8(10) (2013), Theorem 1 and Corollaries 1–2,
https://doi.org/10.1371/journal.pone.0074571; R. E. Kalman, "A new approach to linear filtering
and prediction problems" (1960), https://doi.org/10.1115/1.3662552; B. D. O. Anderson and
J. B. Moore, *Optimal Filtering* (1979), §5.3, Theorem 3.1, and §5.4, Eq. (4.13),
https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF. -/
public theorem_wanted innovationWhiteness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m K : ℕ} (hm : 0 < m)
    (t₀ t₁ : ℕ) (hwindow : t₀ ≤ t₁)
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : Fin K → EuclideanSpace ℝ (Fin n))
    (σ : ℕ → Fin K) (hstatic : ∀ t ∈ Set.Icc t₀ t₁, σ t = σ t₀)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, Measurable (v t))
    (hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 R) μ)
    (hindNoise : iIndepFun v μ)
    (estimate : Ω → EuclideanSpace ℝ (Fin n)) (hestimate : Measurable estimate)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (hP₀ : P₀.PosSemidef)
    (hrestart : HasLaw estimate (multivariateGaussian (θ (σ t₀)) P₀) μ)
    (hindRestart : IndepFun estimate (fun ω (k : ℕ) => v (t₀ + k) ω) μ) :
    let N := t₁ - t₀ + 1
    let y := fun t ω => toEuclideanLin (H t) (θ (σ t)) + v t ω
    let b := fun k ω => predictedBelief
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
      (fun j => (H (t₀ + j))ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ k
      (fun i => y (t₀ + i) ω)
    let e := fun k ω => y (t₀ + k) ω - toEuclideanLin (H (t₀ + k)) (b k ω).mean
    let S := fun k ω => H (t₀ + k) * (b k ω).cov * (H (t₀ + k))ᵀ + R
    let ε := fun (i : Fin N) ω => toEuclideanLin ((CFC.sqrt (S i ω))⁻¹) (e i ω)
    let Q := fun ω => ∑ i : Fin N, ‖ε i ω‖ ^ 2
    iIndepFun ε μ ∧
      (∀ i, HasLaw (ε i) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ) ∧
      HasLaw Q (chiSquareMeasure (m * N)) μ ∧
      ∀ α : ℝ, α ∈ Set.Ioo 0 1 →
        μ {ω | chiSquareCriticalValue (m * N) α < Q ω} = ENNReal.ofReal α

end WantedExt.Biology.InnovationWhitenessWanted
