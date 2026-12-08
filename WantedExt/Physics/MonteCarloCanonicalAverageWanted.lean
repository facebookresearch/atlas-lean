/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sampling.MonteCarlo
public import MathlibExt.Probability.MonteCarloRate
public import MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Monte Carlo estimator of a canonical average -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open Cslib.MachineLearning.Sampling

namespace WantedExt.Physics

/-- For measurable independent samples `X` with common equilibrium law `μ`, `mcEstimate f X n`
is the mean of the observable over the first `n` samples, indexed from zero. Writing
`I = ∫ f dμ` and `σ² = ∫ (f - I)² dμ`, square integrability gives expectation `I`, variance
`σ² / n`, and deviation probability at most `σ² / (n * ε²)` for `n ≥ 1` and `ε > 0`.
Almost-sure convergence to `I` requires only integrability; no measurability assumption on
`f` beyond that supplied by integrability is imposed.

For positive spring constant `κ`, temperature `T`, and Boltzmann constant `k_B`, take the position
law in the oscillator model to be `gaussianReal 0 (k_B * T / κ).toNNReal`. The potential energy
`κ * x² / 2` has mean `k_B * T / 2` and variance `(k_B * T)² / 2`; on the independent product sample
space, the estimator's standard deviation is `sqrt (2 / n)` times that mean.

The sample-mean identities, Chebyshev inequality, and strong law apply to `f ∘ X k`.
The coordinate formulation uses the Bernoulli product measure. Correlated Markov-chain
samples are outside the assumptions.

Source: N. Metropolis and S. Ulam, "The Monte Carlo Method", Journal of the American
Statistical Association 44 (1949), 335–341, doi:10.1080/01621459.1949.10483310. -/
public theorem_wanted monteCarlo_canonicalAverage
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsProbabilityMeasure μ]
    (f : S → ℝ) (X : ℕ → Ω → S)
    (hX : ∀ k, Measurable (X k)) (hLaw : ∀ k, P.map (X k) = μ)
    (hIndep : iIndepFun X P) :
    let I : ℝ := ∫ x, f x ∂μ
    let σ2 : ℝ := ∫ x, (f x - I) ^ 2 ∂μ
    (MemLp f 2 μ → ∀ n : ℕ, 1 ≤ n →
      (∫ ω, mcEstimate f X n ω ∂P) = I ∧
      variance (mcEstimate f X n) P = σ2 / (n : ℝ) ∧
      ∀ ε : ℝ, 0 < ε →
        P {ω | ε ≤ |mcEstimate f X n ω - I|} ≤
          ENNReal.ofReal (σ2 / ((n : ℝ) * ε ^ 2))) ∧
    (Integrable f μ → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => mcEstimate f X n ω) atTop (𝓝 I)) ∧
    (∀ κ T k_B : ℝ, 0 < κ → 0 < T → 0 < k_B →
      let ν : Measure ℝ := gaussianReal 0 (k_B * T / κ).toNNReal
      let U : ℝ → ℝ := fun x => κ * x ^ 2 / 2
      (∫ x, U x ∂ν) = k_B * T / 2 ∧
      (∫ x, (U x - k_B * T / 2) ^ 2 ∂ν) = (k_B * T) ^ 2 / 2 ∧
      ∀ n : ℕ, 1 ≤ n →
        Real.sqrt (variance (mcEstimate U (fun k x => x k) n)
          (Measure.infinitePi fun _ : ℕ => ν)) =
            Real.sqrt (2 / (n : ℝ)) * (k_B * T / 2))

end WantedExt.Physics
