/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Bias from truncating or discarding negative heritability estimates -/

@[expose] public section

namespace WantedExt.Biology.HeritabilityBiasWanted

open MeasureTheory ProbabilityTheory

/-- Bias after replacing negative estimates by zero in the Gaussian reference model. -/
noncomputable def truncationBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, max (ψ + σ * x) 0 ∂gaussianReal 0 1) - ψ

/-- Bias of the mean among nonnegative estimates, using normalized conditioning. -/
noncomputable def discardingBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, (ψ + σ * x)
    ∂cond (gaussianReal 0 1) {x : ℝ | 0 ≤ ψ + σ * x}) - ψ

/-- In the exact Gaussian reference model `Y = ψ + σ * X`, with `X` standard normal,
`ψ ≥ 0` and `σ > 0`, truncation and discarding have the stated expectation-based biases.
Here `Φ` and `φ` are the standard normal CDF and density. The truncation bias is strictly
positive for `ψ > 0` and satisfies the explicit exponential bound; its value at zero is
`σ / √(2π)`. The selection probability is `Φ (ψ / σ)`. Discarding has the inverse-Mills
formula and equals the truncation bias plus `ψ * Φ (-ψ / σ)`, divided by that probability.
At zero its bias is twice the truncation bias; for positive `ψ` it strictly exceeds the
truncation bias divided by the selection probability. These are identities for the
Gaussian reference model used to approximate the estimator.

Source: D. Steinsaltz, A. Dahl and K. W. Wachter, "On negative heritability and negative
estimates of heritability", Genetics 215 (2020), 343–357, section "Bias from rejecting
negative heritability estimates", Equation (5), https://doi.org/10.1534/genetics.120.303161.
The equality suggested in the text after Equation (5) holds only at `ψ = 0`; the positive
parameter comparison here retains the additional `ψ * Φ (-ψ / σ)` term. -/
public theorem_wanted heritability_bias_truncation_discarding (ψ σ : ℝ)
    (hψ : 0 ≤ ψ) (hσ : 0 < σ) :
    let a := ψ / σ
    let Φ := cdf (gaussianReal 0 1)
    let φ := gaussianPDFReal 0 1
    truncationBias ψ σ = -ψ * Φ (-a) + σ * φ a ∧
      (0 < ψ →
        0 < truncationBias ψ σ ∧
          truncationBias ψ σ ≤
            σ ^ 3 / (Real.sqrt (2 * Real.pi) * ψ ^ 2) *
              Real.exp (-(ψ ^ 2) / (2 * σ ^ 2))) ∧
      (ψ = 0 → truncationBias ψ σ = σ / Real.sqrt (2 * Real.pi)) ∧
      (gaussianReal 0 1).real {x : ℝ | 0 ≤ ψ + σ * x} = Φ a ∧
      discardingBias ψ σ = σ * φ a / Φ a ∧
      discardingBias ψ σ = (truncationBias ψ σ + ψ * Φ (-a)) / Φ a ∧
      (ψ = 0 →
        discardingBias ψ σ = 2 * σ / Real.sqrt (2 * Real.pi) ∧
          discardingBias ψ σ = 2 * truncationBias ψ σ) ∧
      (0 < ψ → truncationBias ψ σ / Φ a < discardingBias ψ σ)

end WantedExt.Biology.HeritabilityBiasWanted
