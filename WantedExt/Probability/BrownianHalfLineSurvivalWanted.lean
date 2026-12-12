/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Survival probability and Laplace transform of one-dimensional Brownian motion

For the diffusion `X_t = x₀ + √(2D) B_t` started at `x₀ > 0`, with `B` a standard real Brownian
motion and diffusivity `D > 0`, and an absorbing target at `0`, let `T₀ = inf {t ≥ 0 : X_t = 0}`
be the first-passage time to the origin (`∞` if the origin is never reached) and
`Q₀(x₀, t) = P(T₀ > t)` its survival probability. The survival probability is
`erf (x₀ / √(4Dt))`, `T₀` has the Lévy–Smirnov density `x₀ / √(4πDt³) · e^{-x₀² / (4Dt)}`, the
Laplace transforms of `T₀` and of `Q₀` are `e^{-√(s/D) x₀}` and `(1 - e^{-√(s/D) x₀}) / s`, and
the mean hitting time is infinite, since `Q₀(x₀, t) ~ x₀ / √(πDt)` as `t → ∞`.

## Main statements

* `brownianHalfLine_survival_laplace`: the statement above.

## References

* M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic resetting and applications*, J. Phys. A
  53 (2020), 193001; read in arXiv:1910.07993v2, Section 3.2, Eqs. (3.9), (3.10), (3.13) and
  (3.14), and Section 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace MathlibExt.Probability.BrownianHalfLineSurvivalWanted

/-- **Survival probability and Laplace transform of one-dimensional Brownian motion.** Let `B` be
a standard real Brownian motion under `P` (`IsBrownianReal B P`), fix a diffusivity `D > 0` and a
starting point `x₀ > 0`, and set `X_t = x₀ + √(2D) B_t`, so that `Var X_t = 2Dt`. Let
`T₀ = inf {t ≥ 0 : X_t = 0}`, with `inf ∅ = ∞` (`MeasureTheory.hittingAfter X {0} 0`, read in
`ℝ≥0∞`), and let `Q₀(t) = P(T₀ > t)` for real `t ≥ 0`. Then:
* **survival probability:** `Q₀(t) = erf (x₀ / √(4Dt))` for every `t > 0`;
* **Lévy–Smirnov density:** `T₀` has the density `f₀(u) = x₀ / √(4πDu³) · e^{-x₀² / (4Du)}` on
  `(0, ∞)`: `P(T₀ ≤ t) = ∫₀ᵗ f₀(u) du` for every `t ≥ 0`;
* **Laplace transforms:** for every `s > 0`, `E[e^{-s T₀}] = e^{-√(s/D) x₀}`, with `e^{-s · ∞} = 0`
  (the expectation is taken over the event `T₀ < ∞`), and
  `∫₀^∞ e^{-st} Q₀(t) dt = (1 - e^{-√(s/D) x₀}) / s`;
* **infinite mean hitting time:** `Q₀(t) ~ x₀ / √(πDt)` as `t → ∞`, and
  `E[T₀] = ∫₀^∞ Q₀(t) dt = ∞`.

Source: M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic resetting and applications*,
J. Phys. A 53 (2020), 193001; read in arXiv:1910.07993v2, Section 3.2: the survival probability
`Q₀(x₀, t) = erf (x₀ / (2 √(Dt)))` (Eq. (3.14)), its Laplace transform (Eq. (3.13)), the
first-passage density `-∂ₜ Q₀` (Eq. (3.9)) with Laplace transform `1 - s Q̃₀(x₀, s)`
(Eq. (3.10)); Section 3.3: the mean time to reach the origin is infinite. The explicit density
is `-∂ₜ` of Eq. (3.14), and the asymptotics of `Q₀` follow from `erf z ~ 2z / √π` as `z → 0`;
the source states neither formula. -/
public theorem_wanted brownianHalfLine_survival_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {D x₀ : ℝ} (hD : 0 < D)
    (hx₀ : 0 < x₀) :
    let T₀ : Ω → ℝ≥0∞ := fun ω ↦ hittingAfter (fun t ω ↦ x₀ + √(2 * D) * B t ω) {0} 0 ω
    let Q₀ : ℝ → ℝ := fun t ↦ (P {ω | ENNReal.ofReal t < T₀ ω}).toReal
    (∀ t : ℝ, 0 < t → Q₀ t = erf (x₀ / √(4 * D * t))) ∧
    (∀ t : ℝ, 0 ≤ t → P {ω | T₀ ω ≤ ENNReal.ofReal t} =
      ENNReal.ofReal (∫ u in (0 : ℝ)..t,
        x₀ / √(4 * π * D * u ^ 3) * exp (-x₀ ^ 2 / (4 * D * u)))) ∧
    (∀ s : ℝ, 0 < s →
      ∫ ω in {ω | T₀ ω < ⊤}, exp (-s * (T₀ ω).toReal) ∂P = exp (-√(s / D) * x₀)) ∧
    (∀ s : ℝ, 0 < s →
      ∫ t in Ioi (0 : ℝ), exp (-s * t) * Q₀ t = (1 - exp (-√(s / D) * x₀)) / s) ∧
    Tendsto (fun t : ℝ ↦ Q₀ t / (x₀ / √(π * D * t))) atTop (𝓝 1) ∧
    ∫⁻ ω, T₀ ω ∂P = ⊤ ∧ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Q₀ t) = ⊤

end MathlibExt.Probability.BrownianHalfLineSurvivalWanted
