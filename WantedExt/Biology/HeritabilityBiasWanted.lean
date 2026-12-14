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

/-- **Bias of a normal estimate truncated at zero.** For real `ψ` and `σ`, with `X` standard normal,
`E[max (ψ + σ X) 0] − ψ`. -/
noncomputable def truncationBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, max (ψ + σ * x) 0 ∂gaussianReal 0 1) - ψ

/-- **Bias of a normal estimate conditioned to be nonnegative.** For real `ψ` and `σ`, with `X`
standard normal, the mean of `ψ + σ X` conditioned on the event `0 ≤ ψ + σ X`, minus `ψ`. When that
event has probability zero (`σ = 0` and `ψ < 0`), the conditioned measure is zero and the value is
`-ψ`. -/
noncomputable def discardingBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, (ψ + σ * x)
    ∂cond (gaussianReal 0 1) {x : ℝ | 0 ≤ ψ + σ * x}) - ψ

/-- **Bias from truncating or discarding negative estimates.** Let `ψ ≥ 0` and `σ > 0`, let `X` be
standard normal, and write `a = ψ / σ`, `Φ` for the standard normal CDF and `φ` for its density.
* `truncationBias ψ σ = -ψ Φ(-a) + σ φ(a)`.
* If `ψ > 0`, then `0 < truncationBias ψ σ ≤ σ³ / (√(2π) ψ²) · exp(-ψ² / (2σ²))`.
* If `ψ = 0`, then `truncationBias ψ σ = σ / √(2π)`.
* The selection probability `P(0 ≤ ψ + σ X)` is `Φ(a)`.
* `discardingBias ψ σ = σ φ(a) / Φ(a) = (truncationBias ψ σ + ψ Φ(-a)) / Φ(a)`.
* If `ψ = 0`, then `discardingBias ψ σ = 2σ / √(2π) = 2 · truncationBias ψ σ`.
* If `ψ > 0`, then `truncationBias ψ σ / Φ(a) < discardingBias ψ σ`.

Source: D. Steinsaltz, A. Dahl and K. W. Wachter, "On negative heritability and negative
estimates of heritability", Genetics 215 (2020), 343–357, section "Bias from rejecting
negative heritability estimates", https://doi.org/10.1534/genetics.120.303161. Equation (5) and
the two paragraphs after it give, for an approximately normal estimate, the truncation formula,
its positivity and bound for `ψ > 0`, the selection probability `Φ(ψ / σ)` and the doubling of
the bias at `ψ = 0`. The exact value at zero, the inverse-Mills formula, the identity with
`ψ Φ(-a)` and the strict comparison are derived here. -/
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
