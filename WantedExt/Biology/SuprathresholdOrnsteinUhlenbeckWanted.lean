/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Probability.OrnsteinUhlenbeck

@[expose] public section

namespace WantedExt.Biology.SuprathresholdOrnsteinUhlenbeckWanted

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- First passage to `θ` of `X(t) = x₀ exp(-β t) + Y(t)`, with value `⊤` when
the threshold is never reached. -/
noncomputable def firstPassageTime {Ω : Type*} (β x₀ θ : ℝ)
    (Y : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω => x₀ * exp (-β * (t : ℝ)) + Y t ω) {θ} 0

/-- **Lower bound for the suprathreshold Ornstein–Uhlenbeck first-passage density.**
Let `β > 0`, `σ > 0` and `x₀ > θ > 0`. Write the solution of
`dX = -β X dt + σ dW`, `X(0) = x₀`, as `X(t) = x₀ exp(-β t) + Y(t)`, where
`Y` is a zero-start Ornstein–Uhlenbeck process with continuous paths.
There exists a pointwise density `ρ`: at every positive time it is the derivative
of the distribution function of `firstPassageTime`. This identifies its values
pointwise, rather than only up to almost-everywhere equality.
Infinite hitting times remain outside every finite-time distribution event.

For `K = 512 / (9π) * (x₀ / θ - 1)`, `H = β / 32 * (θ / σ)²` and
`u = log(1 + max {8, 1 + x₀² / θ², 8σ² / (βθ²)}) / (2β)`, every `t > u`
satisfies the strict bound `ρ(t) > 2β K exp(-(1 + H) exp(6β t))`.

Source: Peter J. Thomas, "A Lower Bound for the First Passage Time Density of the
Suprathreshold Ornstein-Uhlenbeck Process", Journal of Applied Probability 48 (2011),
420–434, doi:10.1239/jap/1308662636; arXiv:1101.3915, Theorem 1 and Section 3. -/
public theorem_wanted firstPassageDensity_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β σ x₀ θ : ℝ)
    (hβ : 0 < β) (hσ : 0 < σ) (hθ : 0 < θ) (hx₀ : θ < x₀)
    (Y : ℝ≥0 → Ω → ℝ) (hY : IsOrnsteinUhlenbeckFromZero β σ Y P)
    (hcont : ∀ ω, Continuous fun t => Y t ω) :
    let K : ℝ := 512 / (9 * π) * (x₀ / θ - 1)
    let H : ℝ := β / 32 * (θ / σ) ^ 2
    let u : ℝ := log (1 + max (max 8 (1 + x₀ ^ 2 / θ ^ 2))
      (8 * σ ^ 2 / (β * θ ^ 2))) / (2 * β)
    ∃ ρ : ℝ → ℝ,
      (∀ t : ℝ, 0 < t → HasDerivAt
        (fun s : ℝ => (P {ω | firstPassageTime β x₀ θ Y ω ≤
          (s.toNNReal : WithTop ℝ≥0)}).toReal) (ρ t) t) ∧
      ∀ t : ℝ, u < t → 2 * β * K * exp (-(1 + H) * exp (6 * β * t)) < ρ t

end WantedExt.Biology.SuprathresholdOrnsteinUhlenbeckWanted
