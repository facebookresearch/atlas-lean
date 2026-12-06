/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Redox threshold of the Great Oxidation Event

Two primary producers compete for a limiting nutrient: anoxygenic photosynthetic
bacteria, which need ferrous iron, and cyanobacteria, which split water and release
oxygen. The redox threshold is the iron availability at which their per-capita
growth rates agree.

The source (Box 1) takes small positive immigration rates; `Params` allows nonnegative ones
so that the no-immigration case `u₁ = u₂ = 0`, used for the ratio dynamics, is in scope.
-/

@[expose] public section

namespace WantedExt.Biology.RedoxThresholdWanted

/-- **GOE competition parameters.** Reproductive rates `r₁, r₂ > 0` of anoxygenic
phototrophs and cyanobacteria, competition coefficient `c > 0`, immigration rates
`u₁, u₂ ≥ 0` from refuge niches, oxygen production rate `a > 0`, oxygen removal rate
`b > 0` and iron-depletion coefficient `α > 0`. -/
structure Params where
  /-- Reproductive rate of anoxygenic phototrophs. -/
  r₁ : ℝ
  /-- Reproductive rate of cyanobacteria. -/
  r₂ : ℝ
  /-- Competition coefficient. -/
  c : ℝ
  /-- Immigration rate of anoxygenic phototrophs. -/
  u₁ : ℝ
  /-- Immigration rate of cyanobacteria. -/
  u₂ : ℝ
  /-- Oxygen production rate. -/
  a : ℝ
  /-- Oxygen removal rate. -/
  b : ℝ
  /-- Iron-depletion coefficient. -/
  α : ℝ
  /-- The reproductive rate of anoxygenic phototrophs is positive. -/
  r₁_pos : 0 < r₁
  /-- The reproductive rate of cyanobacteria is positive. -/
  r₂_pos : 0 < r₂
  /-- The competition coefficient is positive. -/
  c_pos : 0 < c
  /-- The immigration rate of anoxygenic phototrophs is nonnegative. -/
  u₁_nonneg : 0 ≤ u₁
  /-- The immigration rate of cyanobacteria is nonnegative. -/
  u₂_nonneg : 0 ≤ u₂
  /-- The oxygen production rate is positive. -/
  a_pos : 0 < a
  /-- The oxygen removal rate is positive. -/
  b_pos : 0 < b
  /-- The iron-depletion coefficient is positive. -/
  α_pos : 0 < α

namespace Params

/-- **Redox threshold.** The iron availability `z₁* = r₂ / r₁` at which the per-capita
growth rate `r₁ z₁` of anoxygenic phototrophs equals the rate `r₂` of cyanobacteria. -/
noncomputable def threshold (p : Params) : ℝ := p.r₂ / p.r₁

/-- **Steady-state oxygen.** The oxygen steady state `z₂ = a x₂ / b` of
`ż₂ = a x₂ - b z₂` at cyanobacterial density `x₂`. -/
noncomputable def oxygen (p : Params) (x₂ : ℝ) : ℝ := p.a * x₂ / p.b

/-- **Steady-state iron availability.** `z₁ = 1 / (1 + α z₂)`: oxygen depletes iron. -/
noncomputable def iron (p : Params) (z₂ : ℝ) : ℝ := 1 / (1 + p.α * z₂)

/-- **GOE competition dynamics.** `(x₁, x₂)` solves the model for `t ≥ 0` with iron
availability `z₁`: `ẋ₁ = x₁ (r₁ z₁ - c x) + u₁` and `ẋ₂ = x₂ (r₂ - c x) + u₂` with
`x = x₁ + x₂`, at every time `t ≥ 0`. -/
def IsSolution (p : Params) (x₁ x₂ z₁ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt x₁ (x₁ t * (p.r₁ * z₁ t - p.c * (x₁ t + x₂ t)) + p.u₁) t ∧
    HasDerivAt x₂ (x₂ t * (p.r₂ - p.c * (x₁ t + x₂ t)) + p.u₂) t

/-- **Redox threshold of the Great Oxidation Event.** For `r₁ > r₂`, with `z₁* = r₂ / r₁`:
the per-capita growth rates agree at the threshold (`r₁ z₁* = r₂`); for a solution on
`t ≥ 0` without immigration (`u₁ = u₂ = 0`), at every time `t ≥ 0` with `x₁, x₂ > 0` the
log-ratio of the two producers evolves as `d/dt ln (x₁ / x₂) = r₁ z₁ - r₂`, so on a time
interval `[s, t]` with `0 ≤ s` where `x₁, x₂ > 0` the ratio `x₁ / x₂` is strictly increasing
if `z₁ > z₁*` throughout and strictly decreasing if `z₁ < z₁*` throughout; the oxygen steady
state satisfies `a x₂ - b z₂ = 0`; and under the steady-state relations, for `z₂ ≥ 0`,
`z₁ < z₁*` exactly when `z₂ > (r₁ - r₂) / (α r₂)`, and for `x₂ ≥ 0`, exactly when
`x₂ > b (r₁ - r₂) / (a α r₂)`.

Box 1 of the source gives the equations, the steady states and the transition at
`r₁ z₁ < r₂`. The log-ratio law, the monotonicity of `x₁ / x₂` and the explicit `z₂` and
`x₂` thresholds are derived here from those equations, not stated in the source: subtracting
`d/dt ln x₂ = r₂ - c x` from `d/dt ln x₁ = r₁ z₁ - c x` gives the log-ratio law, and
`1 / (1 + α z₂) < r₂ / r₁` rearranges to `z₂ > (r₁ - r₂) / (α r₂)`, into which `z₂ = a x₂ / b`
is substituted.

Source: A. H. Knoll and M. A. Nowak, "The timetable of evolution", Science Advances
3(5) (2017), e1603076, section "The GOE and its biological consequences" and Box 1
("A simple model for the GOE"), https://doi.org/10.1126/sciadv.1603076. -/
public theorem_wanted redox_threshold (p : Params) (hr : p.r₂ < p.r₁) :
    p.r₁ * p.threshold = p.r₂ ∧
    (∀ (x₁ x₂ z₁ : ℝ → ℝ), p.IsSolution x₁ x₂ z₁ → p.u₁ = 0 → p.u₂ = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 < x₁ t → 0 < x₂ t →
        HasDerivAt (fun t => Real.log (x₁ t / x₂ t)) (p.r₁ * z₁ t - p.r₂) t) ∧
    (∀ (x₁ x₂ z₁ : ℝ → ℝ) (s t : ℝ), p.IsSolution x₁ x₂ z₁ → p.u₁ = 0 → p.u₂ = 0 → 0 ≤ s →
      (∀ τ ∈ Set.Icc s t, 0 < x₁ τ) → (∀ τ ∈ Set.Icc s t, 0 < x₂ τ) →
        ((∀ τ ∈ Set.Icc s t, p.threshold < z₁ τ) →
          StrictMonoOn (fun τ => x₁ τ / x₂ τ) (Set.Icc s t)) ∧
        ((∀ τ ∈ Set.Icc s t, z₁ τ < p.threshold) →
          StrictAntiOn (fun τ => x₁ τ / x₂ τ) (Set.Icc s t))) ∧
    (∀ x₂ : ℝ, p.a * x₂ - p.b * p.oxygen x₂ = 0) ∧
    (∀ z₂ : ℝ, 0 ≤ z₂ →
      (p.iron z₂ < p.threshold ↔ (p.r₁ - p.r₂) / (p.α * p.r₂) < z₂)) ∧
    (∀ x₂ : ℝ, 0 ≤ x₂ →
      (p.iron (p.oxygen x₂) < p.threshold ↔
        p.b * (p.r₁ - p.r₂) / (p.a * p.α * p.r₂) < x₂))

end Params

end WantedExt.Biology.RedoxThresholdWanted
