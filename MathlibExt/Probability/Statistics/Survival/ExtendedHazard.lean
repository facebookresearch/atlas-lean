/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith

/-!
# The hazard of a random time with values in `[0, ∞]`

An event time `T` with values in `[0, ∞]`, such as the time of death in a model where some
individuals never die, has at time `t` the **hazard**

  `lim_{h → 0+} P(t ≤ T < t + h | T ≥ t) / h`,

the rate of events among the individuals still at risk at `t`. The value `T = ∞` stands for "no
event", so such an individual stays at risk forever.

## Main definitions

* `hazardQuotient μ T t h`: the conditional difference quotient `P(t ≤ T < t + h | T ≥ t) / h`.
* `HasHazardAt μ T t l`: the quotient tends to `l` as `h → 0+`.
* `hazard μ T t`: its limit.

## Main results

* `HasHazardAt.hazard_eq`: an existing hazard is the value of `hazard`.
* `hazardQuotient_of_forall_eq_top`, `hasHazardAt_zero_of_forall_eq_top`: a random time that is
  never finite has hazard zero.
* `hasHazardAt_zero_of_neg`: by the convention for negative times, the hazard at a time `t < 0` is
  zero.

## Implementation notes

The conditional probability given `T ≥ t` is Mathlib's conditional measure `μ[|{T ≥ t}]`, which
is the zero measure when `μ(T ≥ t)` is `0` or `∞`; the quotient is then `0`. The time `t` and the
step `h` are real numbers, and `T ≥ t` and `T < t + h` compare `T` with `ENNReal.ofReal t` and
`ENNReal.ofReal (t + h)`, each clipped at `0` separately. So at a time `t < 0` the event
`t ≤ T < t + h` is empty for `0 < h < -t`, and the hazard there is `0` whatever the law of `T`.
The hazard is a real limit.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.Survival

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hazard quotient of a random time in `[0, ∞]`.** For a measure `μ`, a random time
`T : Ω → [0, ∞]`, a time `t` and a step `h`, the conditional probability that `t ≤ T < t + h` given
`T ≥ t`, divided by `h`: `μ(t ≤ T < t + h | T ≥ t) / h`. The conditional probability is read as `0`
when `μ(T ≥ t)` is `0` or `∞`, and the times `t` and `t + h` enter through `ENNReal.ofReal`, each
clipped at `0` separately, so a negative time is read as `0`.

Source: introduced here, for the quotient `h⁻¹ P(T ∈ [t, t + h) | T ≥ t)` whose limit as `h → 0`
is the hazard in R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias
of hazard ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024),
404–438, Eqs. (4), (9) and (10), https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def hazardQuotient (μ : Measure Ω) (T : Ω → ℝ≥0∞) (t h : ℝ) : ℝ :=
  (μ[|{ω | ENNReal.ofReal t ≤ T ω}]).real
      {ω | ENNReal.ofReal t ≤ T ω ∧ T ω < ENNReal.ofReal (t + h)} / h

/-- **Existence of the hazard of a random time in `[0, ∞]`.** `HasHazardAt μ T t l`: the hazard
of `T` at time `t` exists and equals the real number `l`, that is,
`μ(t ≤ T < t + h | T ≥ t) / h` tends to `l` as `h` tends to `0` from above, with the conventions of
`hazardQuotient`: the conditional probability is `0` when `μ(T ≥ t)` is `0` or `∞`, and `t` and
`t + h` enter through `ENNReal.ofReal`, so that at every time `t < 0` the hazard exists and is `0`.

Source: introduced here, for the hazard `lim_{h → 0} h⁻¹ P(T ∈ [t, t + h) | T ≥ t)` of R. A. J.
Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard ratios formalized
using structural causal models", Lifetime Data Analysis 30 (2024), 404–438, Eqs. (4), (9) and
(10), https://doi.org/10.1007/s10985-024-09617-y. -/
def HasHazardAt (μ : Measure Ω) (T : Ω → ℝ≥0∞) (t l : ℝ) : Prop :=
  Tendsto (hazardQuotient μ T t) (𝓝[>] 0) (𝓝 l)

/-- **Hazard of a random time in `[0, ∞]`.** The hazard of `T` at time `t`, the real limit
`lim_{h → 0+} μ(t ≤ T < t + h | T ≥ t) / h`; when the limit does not exist, the value is an
unspecified real number. The conventions are those of `hazardQuotient`: the conditional probability
is `0` when `μ(T ≥ t)` is `0` or `∞`, and `t` and `t + h` enter through `ENNReal.ofReal`, so the
hazard at every time `t < 0` is `0`.

Source: introduced here, for the hazard `lim_{h → 0} h⁻¹ P(T ∈ [t, t + h) | T ≥ t)` of R. A. J.
Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard ratios formalized
using structural causal models", Lifetime Data Analysis 30 (2024), 404–438, Eqs. (4), (9) and
(10), https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def hazard (μ : Measure Ω) (T : Ω → ℝ≥0∞) (t : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (hazardQuotient μ T t)

variable {μ : Measure Ω} {T : Ω → ℝ≥0∞}

/-- **An existing hazard is the value of `hazard`.** If the hazard of `T` at time `t` exists and
equals `l`, then `hazard μ T t = l`.

Source: derived here. -/
theorem HasHazardAt.hazard_eq {t l : ℝ} (h : HasHazardAt μ T t l) : hazard μ T t = l :=
  h.limUnder_eq

/-- **A random time that is never finite has zero hazard quotients.** If `T ω = ∞` for every `ω`,
then `μ(t ≤ T < t + h | T ≥ t) / h = 0` for every time `t` and step `h`.

Source: derived here. -/
theorem hazardQuotient_of_forall_eq_top (hT : ∀ ω, T ω = ∞) (t h : ℝ) :
    hazardQuotient μ T t h = 0 := by
  have hempty : {ω | ENNReal.ofReal t ≤ T ω ∧ T ω < ENNReal.ofReal (t + h)} = ∅ := by
    ext ω
    simp [hT ω]
  simp [hazardQuotient, hempty, measureReal_def]

/-- **A random time that is never finite has hazard zero.** If `T ω = ∞` for every `ω`, then the
hazard of `T` exists and is `0` at every time `t`.

Source: derived here. -/
theorem hasHazardAt_zero_of_forall_eq_top (hT : ∀ ω, T ω = ∞) (t : ℝ) :
    HasHazardAt μ T t 0 := by
  have h : hazardQuotient μ T t = fun _ => 0 := funext (hazardQuotient_of_forall_eq_top hT t)
  rw [HasHazardAt, h]
  exact tendsto_const_nhds

/-- **The hazard at a negative time is zero.** At every time `t < 0` the hazard of `T` exists and
is `0`, whatever the law of `T`: for `0 < h < -t` the time `t + h` is negative, so the event
`t ≤ T < t + h`, read as `0 ≤ T < 0`, is empty. This is a consequence of reading times through
`ENNReal.ofReal`.

Source: derived here. -/
theorem hasHazardAt_zero_of_neg {t : ℝ} (ht : t < 0) : HasHazardAt μ T t 0 := by
  have hmem : Set.Iio (-t) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), hazardQuotient μ T t h = 0 := by
    filter_upwards [hmem] with h hh
    have hneg : t + h ≤ 0 := by
      rw [Set.mem_Iio] at hh
      linarith
    have hempty : {ω | ENNReal.ofReal t ≤ T ω ∧ T ω < ENNReal.ofReal (t + h)} = ∅ := by
      ext ω
      simp [ENNReal.ofReal_of_nonpos hneg]
    simp [hazardQuotient, hempty, measureReal_def]
  exact tendsto_const_nhds.congr' (hev.mono fun h hh => hh.symm)

end MathlibExt.Probability.Statistics.Survival
