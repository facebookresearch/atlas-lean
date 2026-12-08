/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Domains.Chemistry.ProcessBalances.ScalarRecyclePurgeBypass

/-! # Rougher–cleaner circuit with cleaner-tail recycle -/

namespace WantedExt.Chemistry

/-- **Positive fresh feed gives one steady flow below unit gain and none at unit gain.**

Let the fresh valuable-material feed `f₀` be positive. The rougher sends the fraction
`r₁ ∈ [0, 1]` of its valuable-material feed to the cleaner, which sends the fraction
`r₂ ∈ [0, 1]` to final concentrate and returns its tails to the rougher feed.
The cleaner feed is `r₁ * f`, the concentrate is `r₂ * (r₁ * f)`, and the return is
`(1 - r₂) * (r₁ * f)`. Thus the rougher balance is `f = f₀ + returned f`, with
recycle gain `r₁ * (1 - r₂)`.

When the gain is less than one, the unique real steady rougher flow is
`f₀ / (1 - gain)` and is positive. Concentrate flow divided by fresh valuable feed
is `r₁ * r₂ / (1 - r₁ * (1 - r₂))`, which lies in `[0, 1]`.
When `r₁ = 1` and `r₂ = 0`, the gain is one and there is no real steady-flow solution.
The scalar balance is an instance of
`Domains.Chemistry.ProcessBalances.scalar_recycle_purge_bypass`.

These fractions concern valuable material only; they do not determine gangue flows
or product grades, and flotation kinetics are outside this result.

Source: University of Alaska Fairbanks, *AMIT 135: Mill Operations*,
[Lesson 2, “Circuit Mass Balancing”](https://millops.community.uaf.edu/amit-135/amit-135-lesson-2/),
“Two-Product Formula” and “Component Recovery”, for the component balance and recovery
definition. The lesson does not state the recycle closed forms or the unit-gain conclusion. -/
public theorem_wanted rougher_cleaner_recycle (f₀ r₁ r₂ : ℝ) (hf₀ : 0 < f₀)
    (hr₁ : 0 ≤ r₁) (hr₁_le : r₁ ≤ 1) (hr₂ : 0 ≤ r₂) (hr₂_le : r₂ ≤ 1) :
    let cleanerFeed : ℝ → ℝ := fun f => r₁ * f
    let concentrate : ℝ → ℝ := fun f => r₂ * cleanerFeed f
    let returned : ℝ → ℝ := fun f => (1 - r₂) * cleanerFeed f
    let gain : ℝ := r₁ * (1 - r₂)
    let steady : ℝ → Prop := fun f => f = f₀ + returned f
    let recovery : ℝ := r₁ * r₂ / (1 - gain)
    (∀ f : ℝ, steady f ↔ f = f₀ + gain * f) ∧
    (gain < 1 →
      0 < 1 - gain ∧
      (∃! f : ℝ, steady f) ∧
      (∀ f : ℝ, steady f ↔ f = f₀ / (1 - gain)) ∧
      (∀ f : ℝ, steady f → 0 < f ∧ concentrate f / f₀ = recovery) ∧
      0 ≤ recovery ∧ recovery ≤ 1) ∧
    (r₁ = 1 → r₂ = 0 → gain = 1 ∧ ¬ ∃ f : ℝ, steady f)

end WantedExt.Chemistry
