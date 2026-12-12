/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.HarvestedLogisticGamma
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The harvested stochastic logistic model: solution, stationarity and extinction

The page's dynamical statements for the model of
`Domains.Biology.PopulationDynamics.HarvestedLogisticGamma`: the rescaled equation
`dY = Y(1 − Y) dτ + γ Y dB` has the explicit strong solution of item 1; its stationary density
is `statDensity` when `γ² < 2`, and there is none when `γ² ≥ 2`; and for `γ² > 2` the
population goes extinct almost surely.

The algebra behind the stationary density — the rescaling, the Gamma shape, scale and mode,
the existence threshold and the near-zero transition — is proved in the `Domains` module.

## References

* The page's source: a harvested stochastic logistic model with multiplicative noise and its
  Gamma stationary law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

open Domains.Biology.PopulationDynamics.HarvestedLogisticGamma

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.HarvestedLogisticGammaWanted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The explicit strong solution** (item 1). For `y₀ > 0` the rescaled equation
`dY = Y(1 − Y) dτ + γ Y dB` has a unique, global, almost surely positive strong solution,
given by

`Y_τ = y₀ exp((1 − γ²/2)τ + γ B_τ) / (1 + y₀ ∫₀^τ exp((1 − γ²/2)s + γ B_s) ds)`.

Source: the page's item 1 (the explicit strong solution of the rescaled logistic SDE). -/
theorem_wanted exists_explicit_solution {gamma y0 : ℝ} (hγ : 0 < gamma) (hy0 : 0 < y0)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B prob) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ ω, Y 0 ω = y0) ∧ (∀ t ω, 0 < Y t ω) ∧
      (∀ᵐ ω ∂prob, ∀ t : ℝ≥0,
        Y t ω = y0 * Real.exp ((1 - gamma ^ 2 / 2) * t + gamma * B t ω) /
          (1 + y0 * ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp ((1 - gamma ^ 2 / 2) * s + gamma * B (Real.toNNReal s) ω)))

/-- **The stationary density, when `γ² < 2`** (item 2). The normalised `statDensity` is a
stationary density for the rescaled process, and it is the unique one.

Source: the page's item 2 (the Gamma stationary density for `γ² < 2`). -/
theorem_wanted isStationary_statDensity {gamma : ℝ} (hγ0 : 0 < gamma) (hγ : gamma ^ 2 < 2) :
    ∃ M : ℝ, 0 < M ∧ IsStationaryDensity gamma (statDensity gamma M) ∧
      (∫ y in Set.Ioi (0 : ℝ), statDensity gamma M y) = 1

/-- **No stationary density when `γ² ≥ 2`** (item 2). The flux equation has no normalisable
solution on `(0, ∞)`.

Source: the page's item 2. -/
theorem_wanted not_isStationary_of_ge {gamma : ℝ} (hγ : 2 ≤ gamma ^ 2) :
    ¬ ∃ p : ℝ → ℝ, (∀ y, 0 ≤ p y) ∧ IsStationaryDensity gamma p ∧
      (∫ y in Set.Ioi (0 : ℝ), p y) = 1

/-- **Extinction for `γ² > 2`** (item 2). Every positive solution tends to `0` almost surely.

Source: the page's item 2 (`Y_τ → 0` a.s. when `γ² > 2`). -/
theorem_wanted tendsto_zero_of_gt {gamma : ℝ} (hγ : 2 < gamma ^ 2)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B prob) {Y : ℝ≥0 → Ω → ℝ}
    (hpos : ∀ t ω, 0 < Y t ω)
    (hsol : ∀ᵐ ω ∂prob, ∀ t : ℝ≥0,
      Y t ω = Y 0 ω * Real.exp ((1 - gamma ^ 2 / 2) * t + gamma * B t ω) /
        (1 + Y 0 ω * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp ((1 - gamma ^ 2 / 2) * s + gamma * B (Real.toNNReal s) ω))) :
    ∀ᵐ ω ∂prob, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 0)

end WantedExt.Biology.PopulationDynamics.HarvestedLogisticGammaWanted
