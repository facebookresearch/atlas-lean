/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Transport.SerialTankResponse
public import MathlibExt.Probability.Distributions.GammaMoments
public import Mathlib.Probability.Distributions.Exponential

/-! # Residence times of equal stirred tanks in series -/

namespace WantedExt.Chemistry

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- For `n > 0` equal stirred tanks with total residence time `τ > 0`, the normalized bolus
response `p n` is the gamma density with shape `n` and rate `n / τ`. Its law `μ n` has the
displayed lower-incomplete-gamma distribution function, mean `τ`, and variance `τ ^ 2 / n`.
For every `ε > 0`, the probability of a deviation of at least `ε` is at most
`min 1 (τ ^ 2 / (n * ε ^ 2))`, which tends to zero as the tank count grows.
At `τ = 1`, `n = 100`, and `ε = 1 / 2`, this bound is `1 / 25`; one tank has the exponential law.
For `c > 0`, multiplying time by `c` divides the gamma rate by `c`, multiplies the mean by `c`
and variance by `c ^ 2`, and preserves the tolerance event and its bound. Scaling by zero gives
the point mass at zero.

Here residence time is the identity coordinate on the probability law `μ n`; the integral in
the distribution function is the lower incomplete gamma integral. The physical tank count is
`n`, so `Chemistry.Transport.serialTank_bolusResponse` is specialized at `n - 1`.
The moment and scaling APIs are `integral_id_gammaMeasure`, `variance_id_gammaMeasure`, and
`gammaMeasure_map_const_mul`; the deviation estimate uses `meas_ge_le_variance_div_sq`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §8.2.5,
Eqs. 8.16–8.18, pp. 440–441. The concentration and change-of-unit statements are the page's
consequences of the gamma moments, Chebyshev's inequality, and gamma scaling. -/
public theorem_wanted serialTank_residenceTime (n : ℕ) (τ : ℝ) (hn : 0 < n) (hτ : 0 < τ) :
    let p : ℕ → ℝ → ℝ := fun k θ =>
      if 0 ≤ θ then
        ((k : ℝ) / τ) ^ k / ((k - 1).factorial : ℝ) * θ ^ (k - 1) *
          Real.exp (-((k : ℝ) * θ / τ))
      else 0
    let μ : ℕ → Measure ℝ := fun k => volume.withDensity (fun θ => ENNReal.ofReal (p k θ))
    let B : ℕ → ℝ → ℝ := fun k ε => min 1 (τ ^ 2 / ((k : ℝ) * ε ^ 2))
    (p n = gammaPDFReal (n : ℝ) ((n : ℝ) / τ)) ∧
    (μ n = gammaMeasure (n : ℝ) ((n : ℝ) / τ)) ∧
    IsProbabilityMeasure (μ n) ∧
    Measurable (p n) ∧ (∀ θ : ℝ, 0 ≤ p n θ) ∧ (∫ θ, p n θ) = 1 ∧
    (∀ θ : ℝ, 0 ≤ θ →
      (μ n).real (Iic θ) =
        (∫ t in (0 : ℝ)..((n : ℝ) * θ / τ), t ^ (n - 1) * Real.exp (-t)) /
          Real.Gamma (n : ℝ)) ∧
    (∀ θ : ℝ, θ < 0 → (μ n).real (Iic θ) = 0) ∧
    (∫ θ, θ ∂μ n) = τ ∧
    variance id (μ n) = τ ^ 2 / (n : ℝ) ∧
    (∀ ε : ℝ, 0 < ε →
      (μ n).real {θ : ℝ | ε ≤ |θ - τ|} ≤ B n ε ∧
      Tendsto (fun k : ℕ => B k ε) atTop (𝓝 0) ∧
      ∀ c : ℝ, 0 < c →
        (μ n).map (fun θ => c * θ) = gammaMeasure (n : ℝ) ((n : ℝ) / (c * τ)) ∧
        (∫ θ, c * θ ∂μ n) = c * τ ∧
        variance (fun θ => c * θ) (μ n) = c ^ 2 * τ ^ 2 / (n : ℝ) ∧
        {θ : ℝ | c * ε ≤ |c * θ - c * τ|} = {θ : ℝ | ε ≤ |θ - τ|} ∧
        (μ n).real {θ : ℝ | c * ε ≤ |c * θ - c * τ|} =
          (μ n).real {θ : ℝ | ε ≤ |θ - τ|} ∧
        (μ n).real {θ : ℝ | c * ε ≤ |c * θ - c * τ|} ≤ B n ε ∧
        min 1 ((c * τ) ^ 2 / ((n : ℝ) * (c * ε) ^ 2)) = B n ε) ∧
    μ 1 = expMeasure (1 / τ) ∧
    (μ n).map (fun θ : ℝ => (0 : ℝ) * θ) = Measure.dirac 0 ∧
    (τ = 1 → n = 100 →
      B n (1 / 2) = 1 / 25 ∧ (μ n).real {θ : ℝ | 1 / 2 ≤ |θ - τ|} ≤ 1 / 25)

end WantedExt.Chemistry
