/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spiking zone invariance and voltage-parametrised blow-up

Statements about the model of `Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire`, a nonlinear
bidimensional integrate-and-fire neuron `v' = F(v) - w + I(t)`, `w' = a (b v - w)` with an input
`I ≥ I*` on `(τ₀, τ₁)` (`IsSetting`):

* `spikingZone_positivelyInvariant`: the spiking zone `Z*` is positively invariant;
* `deriv_voltage_pos`, `strictMonoOn_voltage`, `voltageParametrisation`: in `Z*`, `v' > 0` and, with
  `v` as the independent variable, the time `T(v)` and the adaptation variable `W(v)` solve
  `dT/dv = 1 / (F(v) - W + I(T))` and `dW/dv = a (b v - W) / (F(v) - W + I(T))`;
* `integrableOn_spikeTime`, `time_le_integral`: the spike time `lim T(v)` is finite;
* `monotoneOn_adaptation`, `adaptation_le_integral`: `w` is nondecreasing, and bounded at the spike
  time if `F(v) ≥ α v^{2 + ε}`;
* `tendsto_adaptation_atTop_quadratic`: for `F(v) = v²` and `a, b > 0` the adaptation variable
  diverges at the spike;
* `euler_mem_spikingZone`, `euler_voltage_strictMono`, `euler_adaptation_monotone`,
  `euler_adaptation_strictMono`, `tendsto_euler_voltage_atTop`: the explicit Euler iterates with a
  step `τ` with `τ a < 1` stay in `Z*`, with `v_n` strictly increasing to `∞` and `w_n`
  nondecreasing, strictly increasing from `n = 1` on if `a, b > 0`.

Not stated here: that fixed-step schemes misplace the spike times and the post-spike adaptation
value (an interpretation), and the hybrid algorithm of the page.

## References

* J. Touboul, *On the simulation of nonlinear bidimensional spiking neuron models*, Neural
  Computation 23 (2011), 1704–1742, <https://doi.org/10.1162/neco_a_00141>; arXiv:1008.1954,
  <https://doi.org/10.48550/arXiv.1008.1954>: Sections 2, 3 and 5.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.AdaptiveIntegrateAndFireWanted

open Set Filter Topology MeasureTheory
open Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire

/-- **The spiking zone is positively invariant.** In the setting `IsSetting` (`I ≥ I*` on
`(τ₀, τ₁)`), a solution on `[t₀, t₁)` with `τ₀ < t₀ < t₁ ≤ τ₁` that starts in the spiking zone
`Z* = Z*(I*, b)` stays in it.

Source: Touboul (2011), Lemma 1 and Theorem 2 (Definition 1 corrected, as on the page). -/
public theorem_wanted spikingZone_positivelyInvariant {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ}
    {Istar τ₀ τ₁ : ℝ} (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀)
    (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁) {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) :
    ∀ t ∈ Ico t₀ t₁, (v t, w t) ∈ spikingZone F b Istar

/-- **In the spiking zone `v' > 0`.** Under the hypotheses of `spikingZone_positivelyInvariant`, the
solution has `F(v(t)) - w(t) + I(t) > 0` for `t ∈ [t₀, t₁)`.

Source: Touboul (2011), Lemma 1 and Theorem 2. -/
public theorem_wanted deriv_voltage_pos {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁)
    {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) :
    ∀ t ∈ Ico t₀ t₁, 0 < F (v t) - w t + I t

/-- **The voltage is strictly increasing.** Under the hypotheses of
`spikingZone_positivelyInvariant`, `t ↦ v(t)` is strictly increasing on `[t₀, t₁)`, so that it is
invertible.

Source: Touboul (2011), Theorem 2. -/
public theorem_wanted strictMonoOn_voltage {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁)
    {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) : StrictMonoOn v (Ico t₀ t₁)

/-- **Parametrisation by the voltage.** Under the hypotheses of `spikingZone_positivelyInvariant`,
the inverse `T` of `t ↦ v(t)` and `W(v) = w(T(v))` satisfy, at every `v(t)` with `t ∈ (t₀, t₁)`,
`dT/dv = 1 / (F(v) - W + I(T))` and `dW/dv = a (b v - W) / (F(v) - W + I(T))`.

Source: Touboul (2011), Theorem 2. -/
public theorem_wanted voltageParametrisation {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁)
    {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) :
    ∃ T W : ℝ → ℝ, (∀ t ∈ Ico t₀ t₁, T (v t) = t ∧ W (v t) = w t) ∧
      ∀ t ∈ Ioo t₀ t₁,
        HasDerivAt T (1 / (F (v t) - W (v t) + I (T (v t)))) (v t) ∧
        HasDerivAt W (a * (b * v t - W (v t)) / (F (v t) - W (v t) + I (T (v t)))) (v t)

/-- **The spike time is finite.** Under the hypotheses of `spikingZone_positivelyInvariant`, the
function `u ↦ 1 / (F(u) - b u + I*)` is integrable on `(v(t₀), ∞)`, and `t - t₀` is at most
`∫_{v(t₀)}^{v(t)} du / (F(u) - b u + I*)` for `t ∈ [t₀, t₁)`; so the spike time
`lim_{v → ∞} T(v)` is at most `t₀` plus the integral over `(v(t₀), ∞)`.

Source: Touboul (2011), Theorem 2 and its proof. -/
public theorem_wanted integrableOn_spikeTime {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁)
    {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) :
    IntegrableOn (fun u => 1 / (F u - b * u + Istar)) (Ioi (v t₀))

/-- **The time to a given voltage is bounded.** Under the hypotheses of
`spikingZone_positivelyInvariant`, `t - t₀ ≤ ∫_{v(t₀)}^{v(t)} du / (F(u) - b u + I*)` for
`t ∈ [t₀, t₁)`.

Source: Touboul (2011), Theorem 2 and its proof. -/
public theorem_wanted time_le_integral {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁)
    {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) :
    ∀ t ∈ Ico t₀ t₁, t - t₀ ≤ ∫ u in v t₀..v t, 1 / (F u - b * u + Istar)

/-- **The adaptation variable is nondecreasing.** Under the hypotheses of
`spikingZone_positivelyInvariant`, `w` is nondecreasing on `[t₀, t₁)`.

Source: Touboul (2011), Theorem 2 and its proof. -/
public theorem_wanted monotoneOn_adaptation {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁)
    {v w : ℝ → ℝ} (hs : IsSolution F a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) : MonotoneOn w (Ico t₀ t₁)

/-- **The adaptation variable is bounded at the spike when `F(v) ≥ α v^{2 + ε}`.** Under the
hypotheses of `spikingZone_positivelyInvariant` and `HasQuadraticGrowth F`, the function
`u ↦ a (b u - w(t₀)) / (F(u) - b u + I*)` is integrable on `(v(t₀), ∞)` and
`w(t) ≤ w(t₀) + ∫_{v(t₀)}^{v(t)} a (b u - w(t₀)) / (F(u) - b u + I*) du` for `t ∈ [t₀, t₁)`; so
`w` is bounded by `w(t₀)` plus the integral over `(v(t₀), ∞)`, and `lim_{v → ∞} W(v)` is finite.

Source: Touboul (2011), Theorem 2 and its proof. -/
public theorem_wanted adaptation_le_integral {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ}
    {Istar τ₀ τ₁ : ℝ} (hS : IsSetting F a b I Istar τ₀ τ₁) (hq : HasQuadraticGrowth F)
    {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁) {v w : ℝ → ℝ}
    (hs : IsSolution F a b I t₀ t₁ v w) (hz : (v t₀, w t₀) ∈ spikingZone F b Istar) :
    IntegrableOn (fun u => a * (b * u - w t₀) / (F u - b * u + Istar)) (Ioi (v t₀)) ∧
      ∀ t ∈ Ico t₀ t₁,
        w t ≤ w t₀ + ∫ u in v t₀..v t, a * (b * u - w t₀) / (F u - b * u + Istar)

/-- **For the quadratic model the adaptation variable diverges at the spike.** For `F(v) = v²`,
`a, b > 0` and an input that is bounded below by `I*` on `(τ₀, τ₁)` and bounded above, a solution on
`[t₀, t₁)` from the spiking zone whose voltage tends to `∞` as `t ↑ t₁` has `w(t) → ∞` as `t ↑ t₁`.

Source: Touboul (2011), Section 3 (the quadratic model "fails its growth assumption"; the
adaptation variable blows up at the times of the spikes). -/
public theorem_wanted tendsto_adaptation_atTop_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting (fun v : ℝ => v ^ 2) a b I Istar τ₀ τ₁) (hI : ∃ C : ℝ, ∀ t, I t ≤ C)
    {t₀ t₁ : ℝ} (h₀ : τ₀ < t₀) (h₁ : t₀ < t₁) (h₂ : t₁ ≤ τ₁) {v w : ℝ → ℝ}
    (hs : IsSolution (fun v : ℝ => v ^ 2) a b I t₀ t₁ v w)
    (hz : (v t₀, w t₀) ∈ spikingZone (fun v : ℝ => v ^ 2) b Istar)
    (hv : Tendsto v (𝓝[<] t₁) atTop) : Tendsto w (𝓝[<] t₁) atTop

/-- **The Euler iterates stay in the spiking zone.** In the setting `IsSetting`, for a step `τ > 0`
with `τ a < 1`, a start `(v₀, w₀)` in `Z*` at a time `t₀` and the input at the times `t₀ + n τ`
bounded below by `I*` (`t₀ + n τ ∈ (τ₀, τ₁)`), every explicit Euler iterate is in `Z*`.

Source: Touboul (2011), Lemma 1 (Definition 1 corrected). -/
public theorem_wanted euler_mem_spikingZone {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ} {Istar τ₀ τ₁ : ℝ}
    (hS : IsSetting F a b I Istar τ₀ τ₁) {τ t₀ : ℝ} (hτ : 0 < τ) (hτa : τ * a < 1)
    (ht : ∀ n : ℕ, t₀ + n * τ ∈ Ioo τ₀ τ₁) {x₀ : ℝ × ℝ} (hx : x₀ ∈ spikingZone F b Istar) :
    ∀ n, euler F a b I τ t₀ x₀ n ∈ spikingZone F b Istar

/-- **The Euler voltage is strictly increasing.** Under the hypotheses of
`euler_mem_spikingZone`, the sequence `v_n` is strictly increasing.

Source: Touboul (2011), Lemma 1. -/
public theorem_wanted euler_voltage_strictMono {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ}
    {Istar τ₀ τ₁ : ℝ} (hS : IsSetting F a b I Istar τ₀ τ₁) {τ t₀ : ℝ} (hτ : 0 < τ)
    (hτa : τ * a < 1) (ht : ∀ n : ℕ, t₀ + n * τ ∈ Ioo τ₀ τ₁) {x₀ : ℝ × ℝ}
    (hx : x₀ ∈ spikingZone F b Istar) : StrictMono fun n => (euler F a b I τ t₀ x₀ n).1

/-- **The Euler adaptation variable is nondecreasing.** Under the hypotheses of
`euler_mem_spikingZone`, the sequence `w_n` is nondecreasing.

Source: Touboul (2011), Lemma 1 (corrected as on the page). -/
public theorem_wanted euler_adaptation_monotone {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ}
    {Istar τ₀ τ₁ : ℝ} (hS : IsSetting F a b I Istar τ₀ τ₁) {τ t₀ : ℝ} (hτ : 0 < τ)
    (hτa : τ * a < 1) (ht : ∀ n : ℕ, t₀ + n * τ ∈ Ioo τ₀ τ₁) {x₀ : ℝ × ℝ}
    (hx : x₀ ∈ spikingZone F b Istar) : Monotone fun n => (euler F a b I τ t₀ x₀ n).2

/-- **The Euler adaptation variable is strictly increasing from `n = 1` on.** Under the hypotheses
of `euler_mem_spikingZone` with `a > 0` and `b > 0`, `w_n < b v_n` and `w_n < w_{n+1}` for every
`n ≥ 1` (not for `n = 0` when `w₀ = b v₀`).

Source: Touboul (2011), Lemma 1 (corrected as on the page: the source prints that both sequences
are strictly increasing, which fails for `a = 0`, `b = 0` and on the line `w₀ = b v₀`). -/
public theorem_wanted euler_adaptation_strictMono {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ}
    {Istar τ₀ τ₁ : ℝ} (hS : IsSetting F a b I Istar τ₀ τ₁) (ha : 0 < a) (hb : 0 < b)
    {τ t₀ : ℝ} (hτ : 0 < τ) (hτa : τ * a < 1) (ht : ∀ n : ℕ, t₀ + n * τ ∈ Ioo τ₀ τ₁)
    {x₀ : ℝ × ℝ} (hx : x₀ ∈ spikingZone F b Istar) :
    ∀ n : ℕ, 1 ≤ n → (euler F a b I τ t₀ x₀ n).2 < b * (euler F a b I τ t₀ x₀ n).1 ∧
      (euler F a b I τ t₀ x₀ n).2 < (euler F a b I τ t₀ x₀ (n + 1)).2

/-- **The Euler voltage tends to `∞`.** Under the hypotheses of `euler_mem_spikingZone`, `v_n → ∞`
as `n → ∞`: the iterates do not blow up in finite steps, but go to infinity.

Source: Touboul (2011), Lemma 1. -/
public theorem_wanted tendsto_euler_voltage_atTop {F : ℝ → ℝ} {a b : ℝ} {I : ℝ → ℝ}
    {Istar τ₀ τ₁ : ℝ} (hS : IsSetting F a b I Istar τ₀ τ₁) {τ t₀ : ℝ} (hτ : 0 < τ)
    (hτa : τ * a < 1) (ht : ∀ n : ℕ, t₀ + n * τ ∈ Ioo τ₀ τ₁) {x₀ : ℝ × ℝ}
    (hx : x₀ ∈ spikingZone F b Istar) :
    Tendsto (fun n => (euler F a b I τ t₀ x₀ n).1) atTop atTop

end WantedExt.Biology.Neuroscience.AdaptiveIntegrateAndFireWanted
