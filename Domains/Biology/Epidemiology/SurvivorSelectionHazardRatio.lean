/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.ExtendedHazard
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# A structural causal model of frailty and effect modification for hazard ratios

Post, van den Heuvel and Putter's structural causal model of a time-to-event outcome: each
individual has a latent frailty `U₀`, a latent effect modifier `U₁` and a uniform noise `N_T`
independent of them. Under the intervention that sets the exposure to level `a`, the individual's
hazard is `λ^a(t) = f₀(t, U₀) f₁(t, U₁, a)` with `f₁(t, U₁, 0) = 1`, so that the multiplier
`f₁(t, U₁, a)` is the individual's hazard ratio `λ^a(t) / λ^0(t)` wherever `f₀(t, U₀) > 0`, and the
potential event time is the infimum

  `T^a = inf {t > 0 : exp (-∫₀ᵗ λ^a(s) ds) ≤ N_T}`

in `[0, ∞]`, which the source writes as a minimum.

The observed event time is `T = T^A` for the assigned exposure `A` (causal consistency).

## Main definitions

* `FrailtySCM P 𝓤₀ 𝓤₁ E`: the model under the probability measure `P`.
* `FrailtySCM.individualHazard`, `FrailtySCM.cumulativeHazard`: `λ^a(t)` and `∫₀ᵗ λ^a(s) ds`.
* `FrailtySCM.potentialTime`, `FrailtySCM.observedTime`: `T^a` and `T = T^A`, with values in
  `[0, ∞]`.
* `FrailtySCM.survivors`: the event `T^a ≥ t`.
* `FrailtySCM.causalHazardRatio`: the causal hazard ratio `E[λ^a(t)] / E[λ^0(t)]`.
* `FrailtySCM.survivorMarginalizedCausalHazardRatio`: the ratio
  `E[λ^a(t) | T^a ≥ t] / E[λ^0(t) | T^0 ≥ t]` of hazards averaged over the survivors of each
  counterfactual world.
* `FrailtySCM.observedHazardRatio`: the ratio of the hazards of `T` in the arms `A = a` and
  `A = 0`.
* `FrailtySCM.IsIndividualHazardAt`, `FrailtySCM.HasLocalHazardEnvelopeAt`: regularity of the
  individual hazards at a time.

## Implementation notes

The source writes the exposure as `A = f_A(N_A)` with `f_A` an inverse distribution function and
`N_A` uniform; the model takes the measurable exposure `A` itself, whose law is arbitrary. The
infimum defining `T^a` is taken in `[0, ∞]`, so `T^a = ∞` when the condition holds at no time
`t > 0`: an individual whose cumulative hazard stays below `-log N_T` never has the event.
Expectations are Bochner integrals, read as `0` for a function that is not integrable, and the
conditional expectation given an event `B` is the integral against Mathlib's conditional measure
`P[|B]`, the zero measure when `P(B) = 0`. A ratio with denominator `0` is `0`.

## References

* R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard ratios
  formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438, SCM (2),
  Eq. (4), Definition 1 and Eqs. (9), (10), https://doi.org/10.1007/s10985-024-09617-y (open
  access, PMC11300553).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.Survival
open scoped ENNReal

/-- **Structural causal model with frailty and effect modification.** Under a measure `P` on `Ω`, an
individual has, as measurable functions on `Ω`, a latent frailty `U₀` (`frailty`) in `𝓤₀`, a latent
effect modifier `U₁` (`modifier`) in `𝓤₁`, a real noise `N_T` (`noise`) uniformly distributed on
`[0, 1]` and independent of `(U₀, U₁)`, and an assigned exposure `A` (`exposure`) in a measurable
space `E` whose element `0` is the unexposed level. The individual hazard under exposure level `a`
at time `t` is `f₀(t, U₀) f₁(t, U₁, a)`, where the baseline `f₀` (`baseline`) and the effect `f₁`
(`effect`) are nonnegative, `f₀` is jointly measurable in time and frailty, `f₁` is jointly
measurable in time and modifier at each fixed exposure level, the effect of the unexposed level is
`f₁(t, u, 0) = 1`, and for every frailty `u₀`, modifier `u₁` and level `a` the hazard
`s ↦ f₀(s, u₀) f₁(s, u₁, a)` is integrable on `[0, t]` for every `t ≥ 0`. No independence of `A`
from the latent variables is assumed here: that is the randomization a theorem may assume.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2) with the product form `f_λ(t, U₀, U₁, a) = f₀(t, U₀) f₁(t, U₁, a)`, `f₁(t, U₁, 0) = 1` of
Sect. 2, https://doi.org/10.1007/s10985-024-09617-y; the exposure is taken directly rather than as
`f_A(N_A)`. -/
structure FrailtySCM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (𝓤₀ 𝓤₁ E : Type*)
    [MeasurableSpace 𝓤₀] [MeasurableSpace 𝓤₁] [MeasurableSpace E] [Zero E] where
  /-- The latent frailty `U₀`. -/
  frailty : Ω → 𝓤₀
  /-- The latent effect modifier `U₁`. -/
  modifier : Ω → 𝓤₁
  /-- The noise `N_T` of the event time. -/
  noise : Ω → ℝ
  /-- The assigned exposure level `A`. -/
  exposure : Ω → E
  /-- The baseline hazard `f₀(t, u₀)` of an unexposed individual with frailty `u₀`. -/
  baseline : ℝ → 𝓤₀ → ℝ
  /-- The multiplier `f₁(t, u₁, a)` of the hazard under exposure level `a` for an individual with
  modifier `u₁`: the individual's hazard ratio wherever the baseline is positive. -/
  effect : ℝ → 𝓤₁ → E → ℝ
  measurable_frailty : Measurable frailty
  measurable_modifier : Measurable modifier
  measurable_noise : Measurable noise
  measurable_exposure : Measurable exposure
  measurable_baseline : Measurable (Function.uncurry baseline)
  measurable_effect : ∀ a, Measurable fun p : ℝ × 𝓤₁ => effect p.1 p.2 a
  baseline_nonneg : ∀ t u₀, 0 ≤ baseline t u₀
  effect_nonneg : ∀ t u₁ a, 0 ≤ effect t u₁ a
  /-- The unexposed level does not change the hazard. -/
  effect_zero : ∀ t u₁, effect t u₁ 0 = 1
  /-- Each individual hazard is integrable on every `[0, t]`. -/
  intervalIntegrable_hazard : ∀ u₀ u₁ a t, 0 ≤ t →
    IntervalIntegrable (fun s => baseline s u₀ * effect s u₁ a) volume 0 t
  /-- The noise is uniformly distributed on `[0, 1]`. -/
  noise_isUniform : pdf.IsUniform noise (Icc 0 1) P
  /-- The noise is independent of the latent variables. -/
  indepFun_latent_noise : IndepFun (fun ω => (frailty ω, modifier ω)) noise P

namespace FrailtySCM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {𝓤₀ 𝓤₁ E : Type*}
  [MeasurableSpace 𝓤₀] [MeasurableSpace 𝓤₁] [MeasurableSpace E] [Zero E]
  (M : FrailtySCM P 𝓤₀ 𝓤₁ E)

/-- **Individual hazard.** The hazard `λ^a(t) = f₀(t, U₀) f₁(t, U₁, a)` at time `t` of the
individual `ω` under exposure level `a`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2) and Sect. 2, https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def individualHazard (a : E) (t : ℝ) (ω : Ω) : ℝ :=
  M.baseline t (M.frailty ω) * M.effect t (M.modifier ω) a

/-- **Individual cumulative hazard.** `Λ^a(t) = ∫₀ᵗ λ^a(s) ds` for the individual `ω` under
exposure level `a`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2), https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def cumulativeHazard (a : E) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, M.individualHazard a s ω

/-- **Potential event time.** The event time of the individual `ω` under the intervention that
sets the exposure to level `a`: the infimum `T^a` in `[0, ∞]` of the times `t > 0` with
`exp (-∫₀ᵗ λ^a(s) ds) ≤ N_T`, which is `∞` when there is no such time. The source writes it as
`min {t > 0 : exp (-Λ^a(t)) ≤ N_T}`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2), https://doi.org/10.1007/s10985-024-09617-y; the value `∞` is the convention here. -/
noncomputable def potentialTime (a : E) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t ∧ Real.exp (-M.cumulativeHazard a t ω) ≤ M.noise ω), ENNReal.ofReal t

/-- **Observed event time.** `T = T^A`, the potential event time under the assigned exposure
(causal consistency).

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
Sect. 2 and SCM (2), https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def observedTime (ω : Ω) : ℝ≥0∞ :=
  M.potentialTime (M.exposure ω) ω

/-- **Survivors of a counterfactual world.** The event `T^a ≥ t` that the potential event time
under exposure level `a` is at least `t`; a negative `t` is read as `0`, so the event is then
certain.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
Sect. 4, https://doi.org/10.1007/s10985-024-09617-y. -/
def survivors (a : E) (t : ℝ) : Set Ω :=
  {ω | ENNReal.ofReal t ≤ M.potentialTime a ω}

/-- **Causal hazard ratio.** `CHR(t) = E[λ^a(t)] / E[λ^0(t)]`, the ratio of the population averages
of the individual hazards at time `t` in the worlds where everyone is exposed to level `a` and
where nobody is exposed; since `f₁(t, u, 0) = 1`, the denominator is `E[f₀(t, U₀)]`. An expectation
of a non-integrable function is read as `0`, and so is a ratio with denominator `0`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
Definition 1 (Eq. 8), https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def causalHazardRatio (a : E) (t : ℝ) : ℝ :=
  (∫ ω, M.individualHazard a t ω ∂P) / ∫ ω, M.individualHazard 0 t ω ∂P

/-- **Survivor-marginalized causal hazard ratio.**
`SMCHR(t) = E[λ^a(t) | T^a ≥ t] / E[λ^0(t) | T^0 ≥ t]`, in which each expectation averages the
individual hazards over the survivors to time `t` of its own counterfactual world; since
`f₁(t, u, 0) = 1`, the denominator is `E[f₀(t, U₀) | T^0 ≥ t]`. A conditional expectation is the
integral against the conditional measure, read as `0` for a non-integrable function or an event of
probability `0`, and a ratio with denominator `0` is `0`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438, the
right-hand side of Theorem 2, https://doi.org/10.1007/s10985-024-09617-y; the source's Eq. (10)
defines the SMCHR as the ratio of the hazards of `T^a` and `T^0`, which its Theorem 2 equates with
this ratio of conditional expectations. -/
noncomputable def survivorMarginalizedCausalHazardRatio (a : E) (t : ℝ) : ℝ :=
  (∫ ω, M.individualHazard a t ω ∂P[|M.survivors a t]) /
    ∫ ω, M.individualHazard 0 t ω ∂P[|M.survivors 0 t]

/-- **Observed hazard ratio.** `OHR(t)`, the ratio of the hazard at time `t` of the observed event
time `T` given `T ≥ t` in the arm `A = a` to that in the arm `A = 0`, each hazard being
`lim_{h → 0+} P(t ≤ T < t + h | T ≥ t, A = b) / h` (`hazard`, an unspecified value when the limit
does not exist). A conditional probability given an event of probability `0` is read as `0`, and a
ratio with denominator `0` is `0`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
Eq. (9), https://doi.org/10.1007/s10985-024-09617-y. -/
noncomputable def observedHazardRatio (a : E) (t : ℝ) : ℝ :=
  hazard (P[|M.exposure ⁻¹' {a}]) M.observedTime t /
    hazard (P[|M.exposure ⁻¹' {0}]) M.observedTime t

/-- **Right derivative of the individual cumulative hazard.** For almost every individual, the
cumulative hazard `s ↦ Λ^a(s) = ∫₀ˢ λ^a` under exposure level `a` (an oriented integral when
`s < 0`) has right derivative `λ^a(t)` at time `t`.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2) and Eq. (4), which require that `λ^a(t)` equal the hazard of the potential outcome given
`U₀` and `U₁`, https://doi.org/10.1007/s10985-024-09617-y. -/
def IsIndividualHazardAt (a : E) (t : ℝ) : Prop :=
  ∀ᵐ ω ∂P, HasDerivWithinAt (fun s => M.cumulativeHazard a s ω) (M.individualHazard a t ω)
    (Ici t) t

/-- **A local envelope of the individual hazards among survivors.** There are `δ > 0` and a
real function `g` integrable against the conditional measure `P[|T^a ≥ t]` such that, for almost
every individual with `T^a ≥ t`, the individual hazard `λ^a(s)` under exposure level `a` is at most
`g` at every time `s ∈ (t, t + δ)`.

Source: introduced here, as the domination that the proof of Theorem 2 of R. A. J. Post, E. R. van
den Heuvel and H. Putter, "The built-in selection bias of hazard ratios formalized using
structural causal models", Lifetime Data Analysis 30 (2024), 404–438, Appendix A.2,
https://doi.org/10.1007/s10985-024-09617-y, uses: it bounds the individual quotients by the
hazard at a maximizing time `t*` in `(t, t + h̃)`. -/
def HasLocalHazardEnvelopeAt (a : E) (t : ℝ) : Prop :=
  ∃ δ > 0, ∃ g : Ω → ℝ, Integrable g (P[|M.survivors a t]) ∧
    ∀ᵐ ω ∂P[|M.survivors a t], ∀ s ∈ Ioo t (t + δ), M.individualHazard a s ω ≤ g ω

end FrailtySCM

end Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio
