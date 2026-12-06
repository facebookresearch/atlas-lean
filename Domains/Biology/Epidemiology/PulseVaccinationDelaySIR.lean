/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DistributedDelayLinear
public import MathlibExt.Analysis.ODE.ImpulsiveLinear
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An SIR model with pulse vaccination and distributed time delay

Gao, Teng, Nieto and Torres (2007) study the SIR model with distributed time delay in which time
is scaled so that infected individuals leave at rate `1`: `μ` is the birth and death rate, `R₀`
the basic reproduction number and `f ≥ 0` a delay kernel on `[0, h]` with `∫₀ʰ f = 1` describing
the delay between infection and infectiousness, with survival `e^{-μs}` over the delay `s`. A
fraction `θ ∈ (0, 1)` of the susceptibles is vaccinated at every time `kτ`, `k = 0, 1, 2, …`:

  `S'(t) = μ - R₀ ∫₀ʰ f(s) S(t - s) I(t - s) e^{-μs} ds - μ S(t)`,
  `I'(t) = R₀ ∫₀ʰ f(s) S(t - s) I(t - s) e^{-μs} ds - I(t)`, `t ≠ kτ`,
  `S(kτ⁺) = (1 - θ) S(kτ)`, `I(kτ⁺) = I(kτ)`.

Solutions (`Params.IsSolution`) have a continuous history on `[-h, 0]`. Without infection the
susceptibles follow the impulsive linear equation of
`MathlibExt.Analysis.ODE.ImpulsiveLinear` with `a = b = μ`, whose periodic solution is
(`Params.periodicSusceptible_eq`)

  `S̃ₑ(t) = 1 - θ e^{-μ (t - kτ)} / (1 - (1 - θ) e^{-μτ})` for `kτ < t ≤ (k + 1) τ`,

so that `(S̃ₑ, 0)` is the infection-free periodic solution (`Params.isSolution_infectionFree`).
Its largest value, just before each pulse, is `(1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ})`, and

  `R* = R₀ (1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ})`, `R_* = (1 - θ) e^{-μh} R*`

(`Params.eradicationNumber`, `Params.persistenceNumber`). If `R* < 1`, every nonnegative solution
approaches `(S̃ₑ, 0)` (`Params.tendsto_of_eradicationNumber_lt_one`, Theorem 1): the susceptibles
are eventually below `S̃ₑ + ε`, the infected then satisfy a linear distributed-delay inequality with
`R₀ (max S̃ₑ + ε) < 1` and vanish (`MathlibExt.Analysis.ODE.DistributedDelayLinear`), and the
susceptibles then approach `S̃ₑ` from below as well. `R* < 1` holds whenever `R₀ ≤ 1`
(Corollary 1); it is equivalent to `θ > θ* = (R₀ - 1)(e^{μτ} - 1)` and, for `R₀ > 1`, to
`τ < τ_* = (1/μ) ln(1 + θ / (R₀ - 1))` (Corollary 2). Under the hypotheses of Corollaries 3–5,
their conditions `θ < θ_*`, `τ > τ^*` and `h < h_*` are each equivalent to `R_* > 1`
(`Params.one_lt_persistenceNumber_iff_lt_endemicFraction`, …).

The persistence and permanence statements for `R_* > 1` (Theorems 2 and 3) are in
`WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted`.

The source works with solutions in `{(S, I) : 0 ≤ S, I ≤ 1}` ("positive solutions"); Theorem 1
here is stated for every solution that stays nonnegative on `[-h, ∞)`.

## Main definitions

* `Params`, `Params.Admissible`, `Params.incidence`, `Params.IsSolution`.
* `Params.periodicSusceptible`: `S̃ₑ`.
* `Params.eradicationNumber`, `Params.persistenceNumber`: `R*` and `R_*`.
* `Params.eradicationFraction`, `Params.eradicationPeriod`: `θ*` and `τ_*`.
* `Params.endemicFraction`, `Params.endemicPeriod`, `Params.endemicDelay`: `θ_*`, `τ^*`, `h_*`.

## Main results

* `Params.periodicSusceptible_eq`, `Params.isSolution_infectionFree`: Eq. (22) and the
  infection-free periodic solution.
* `Params.tendsto_of_eradicationNumber_lt_one`: Theorem 1.
* `Params.tendsto_of_R₀_le_one`, `Params.tendsto_of_eradicationFraction_lt`,
  `Params.tendsto_of_lt_eradicationPeriod`: Corollaries 1 and 2.
* `Params.eradicationNumber_lt_one_iff_eradicationFraction_lt`,
  `Params.eradicationNumber_lt_one_iff_lt_eradicationPeriod`: the thresholds of Corollary 2.
* `Params.one_lt_persistenceNumber_iff_lt_endemicFraction`,
  `Params.one_lt_persistenceNumber_iff_endemicPeriod_lt`,
  `Params.one_lt_persistenceNumber_iff_lt_endemicDelay`: the thresholds of Corollaries 3–5.
* `Params.persistenceNumber_lt_eradicationNumber`: `R_* < R*`.
* `Params.eventually_fixedPoint_sub_le`: for `μ > R₀`, the susceptibles of a solution with
  values in `[0, 1]` stay eventually above a positive level (the first half of the proof of
  Theorem 3).

## References

* S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007),
  64870, Sections 1–3 (Eqs. (5), (10)–(13), (21)–(26), Theorem 1, Corollaries 1–5) and the
  Appendix (proof of Theorem 1), doi:10.1155/2007/64870.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Analysis.ODE.ImpulsiveLinear (IsPulsed periodicSolution periodicMax fixedPoint)
open MathlibExt.Analysis.ODE.DistributedDelayLinear (IsDelayKernel)

namespace Domains.Biology.Epidemiology.PulseVaccinationDelaySIR

/-- **Pulse-vaccination SIR model with distributed delay: parameters.** The birth and death rate
`μ`, the basic reproduction number `R₀`, the maximal delay `h`, the delay kernel `f`, the
vaccinated fraction `θ` and the pulse period `τ`, in the time unit in which infected individuals
leave at rate `1`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 1, Eqs. (5), (8) and (10). -/
structure Params where
  /-- Birth and death rate. -/
  μ : ℝ
  /-- Basic reproduction number. -/
  R₀ : ℝ
  /-- Maximal delay between infection and infectiousness. -/
  h : ℝ
  /-- Delay kernel on `[0, h]`. -/
  f : ℝ → ℝ
  /-- Vaccinated fraction at each pulse. -/
  θ : ℝ
  /-- Pulse period. -/
  τ : ℝ

namespace Params

variable (p : Params)

/-- **Pulse-vaccination SIR model with distributed delay: standing assumptions.** `μ, R₀, h > 0`,
`0 < θ < 1`, `τ > 0`, and `f` is a delay kernel on `[0, h]` (`f ≥ 0`, integrable,
`∫₀ʰ f = 1`).

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 1, Eqs. (5) and (10) (the source also takes `f` square integrable). -/
structure Admissible : Prop where
  μ_pos : 0 < p.μ
  R₀_pos : 0 < p.R₀
  h_pos : 0 < p.h
  θ_pos : 0 < p.θ
  θ_lt_one : p.θ < 1
  τ_pos : 0 < p.τ
  kernel : IsDelayKernel p.h p.f

/-- **Incidence.** `R₀ ∫₀ʰ f(s) S(t - s) I(t - s) e^{-μs} ds`, the rate at which infected
individuals become infectious at time `t`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 1, Eqs. (4) and (11). -/
noncomputable def incidence (S I : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.R₀ * ∫ s in 0..p.h, p.f s * S (t - s) * I (t - s) * exp (-p.μ * s)

/-- **Pulse-vaccination SIR model with distributed delay: solutions.** `(S, I)` solves the model
with history on `[-h, 0]`: `S` is continuous on `[-h, 0]`, left-continuous at the pulse times
`(k + 1) τ` and jumps to `(1 - θ) S(kτ)` right after every pulse time `kτ`, `k ≥ 0`
(`IsPulsed`); `I` is continuous on `[-h, ∞)`; and on every interval `(kτ, (k + 1) τ)`,
`S' = μ - incidence - μ S` and `I' = incidence - I`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 1, Eqs. (11) and (12). -/
structure IsSolution (S I : ℝ → ℝ) : Prop where
  pulsed : IsPulsed p.θ p.τ S
  hasDerivAt_S : ∀ k : ℕ, ∀ t ∈ Ioo (k * p.τ) ((k + 1) * p.τ),
    HasDerivAt S (p.μ - p.incidence S I t - p.μ * S t) t
  hasDerivAt_I : ∀ k : ℕ, ∀ t ∈ Ioo (k * p.τ) ((k + 1) * p.τ),
    HasDerivAt I (p.incidence S I t - I t) t
  continuousOn_S : ContinuousOn S (Icc (-p.h) 0)
  continuousOn_I : ContinuousOn I (Ici (-p.h))

/-- **Periodic susceptible fraction without infection.** `S̃ₑ`, the periodic solution of
`S' = μ - μ S` with `S(kτ⁺) = (1 - θ) S(kτ)` (`periodicSolution μ μ θ τ`).

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eqs. (21) and (22). -/
noncomputable def periodicSusceptible (t : ℝ) : ℝ :=
  periodicSolution p.μ p.μ p.θ p.τ t

/-- **Eradication number.** `R* = R₀ (1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ})`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (23). -/
noncomputable def eradicationNumber : ℝ :=
  p.R₀ * ((1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)))

/-- **Persistence number.** `R_* = (1 - θ) e^{-μh} R*`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorem 2. -/
noncomputable def persistenceNumber : ℝ :=
  (1 - p.θ) * exp (-p.μ * p.h) * p.eradicationNumber

/-- **Eradication threshold of the vaccinated fraction.** `θ* = (R₀ - 1)(e^{μτ} - 1)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (24). -/
noncomputable def eradicationFraction : ℝ :=
  (p.R₀ - 1) * (exp (p.μ * p.τ) - 1)

/-- **Eradication threshold of the pulse period.** `τ_* = (1/μ) ln(1 + θ / (R₀ - 1))`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (24). -/
noncomputable def eradicationPeriod : ℝ :=
  1 / p.μ * log (1 + p.θ / (p.R₀ - 1))

/-- **Endemic threshold of the vaccinated fraction.**
`θ_* = (R₀ e^{-μh} - 1)(e^{μτ} - 1) / (R₀ e^{-μh} (e^{μτ} - 1) + 1)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (26). -/
noncomputable def endemicFraction : ℝ :=
  (p.R₀ * exp (-p.μ * p.h) - 1) * (exp (p.μ * p.τ) - 1) /
    (p.R₀ * exp (-p.μ * p.h) * (exp (p.μ * p.τ) - 1) + 1)

/-- **Endemic threshold of the pulse period.**
`τ^* = (1/μ) ln(1 + θ / (R₀ e^{-μh} (1 - θ) - 1))`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (26). -/
noncomputable def endemicPeriod : ℝ :=
  1 / p.μ * log (1 + p.θ / (p.R₀ * exp (-p.μ * p.h) * (1 - p.θ) - 1))

/-- **Endemic threshold of the maximal delay.**
`h_* = (1/μ) ln(R₀ (1 - θ)(1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ}))`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (26). -/
noncomputable def endemicDelay : ℝ :=
  1 / p.μ * log (p.R₀ * (1 - p.θ) * (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)))

variable {p}

private theorem denom_pos' (hp : p.Admissible) : 0 < 1 - (1 - p.θ) * exp (-p.μ * p.τ) := by
  have he : exp (-p.μ * p.τ) < 1 := exp_lt_one_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
  have : (1 - p.θ) * exp (-p.μ * p.τ) < 1 := by
    calc (1 - p.θ) * exp (-p.μ * p.τ) ≤ 1 * exp (-p.μ * p.τ) :=
          mul_le_mul_of_nonneg_right (by linarith [hp.θ_pos]) (exp_pos _).le
      _ < 1 := by rw [one_mul]; exact he
  linarith

/-- **Eq. (22).** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on
`[0, h]`) and `kτ < t ≤ (k + 1) τ`, `S̃ₑ(t) = 1 - θ e^{-μ (t - kτ)} / (1 - (1 - θ) e^{-μτ})`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (22). -/
theorem periodicSusceptible_eq (hp : p.Admissible) {k : ℤ} {t : ℝ}
    (ht : t ∈ Ioc (k * p.τ) ((k + 1) * p.τ)) :
    p.periodicSusceptible t =
      1 - p.θ / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) * exp (-p.μ * (t - k * p.τ)) := by
  have hD := denom_pos' hp
  have hμ := hp.μ_pos.ne'
  rw [periodicSusceptible, MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_eq hp.τ_pos ht,
    fixedPoint, div_self hμ]
  generalize exp (-p.μ * p.τ) = E at *
  generalize hDd : 1 - (1 - p.θ) * E = D at *
  field_simp
  rw [← hDd]
  ring

/-- **Largest susceptible fraction without infection.** For admissible parameters
(`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on `[0, h]`),
`S̃ₑ(t) ≤ (1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ})`, with equality at the pulse time `τ`, so that
`R* = R₀ · max S̃ₑ`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eqs. (22) and (23). -/
theorem periodicSusceptible_le (hp : p.Admissible) (t : ℝ) :
    p.periodicSusceptible t ≤ (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) ∧
      p.periodicSusceptible p.τ = (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) ∧
      p.eradicationNumber =
        p.R₀ * ((1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ))) := by
  have hmax : periodicMax p.μ p.μ p.θ p.τ =
      (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) := by
    rw [periodicMax, div_self hp.μ_pos.ne', one_mul]
  refine ⟨?_, ?_, rfl⟩
  · rw [← hmax]
    exact MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_le_periodicMax hp.μ_pos.le
      hp.μ_pos hp.τ_pos hp.θ_pos.le t
  · rw [← hmax, periodicSusceptible]
    simpa using MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_mul_period
      (a := p.μ) hp.μ_pos hp.τ_pos hp.θ_pos.le 1

/-- **The infection-free periodic solution.** For admissible parameters (`μ, R₀, h, τ > 0`,
`0 < θ < 1`, `f` a delay kernel on `[0, h]`), `(S̃ₑ, 0)` on `(0, ∞)`, with the constant history
`S̃ₑ(0)`, solves the model.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eqs. (21) and (22). -/
theorem isSolution_infectionFree (hp : p.Admissible) :
    p.IsSolution (fun t => p.periodicSusceptible (max t 0)) (fun _ => 0) := by
  have hu := MathlibExt.Analysis.ODE.ImpulsiveLinear.isSolution_periodicSolution
    (a := p.μ) hp.μ_pos hp.τ_pos hp.θ_pos.le
  have heq : ∀ x, 0 < x → (fun t => p.periodicSusceptible (max t 0)) =ᶠ[𝓝 x]
      periodicSolution p.μ p.μ p.θ p.τ := fun x hx => by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [periodicSusceptible, max_eq_left (le_of_lt (mem_Ioi.mp ht))]
  have hinc : ∀ S t, p.incidence S (fun _ => 0) t = 0 := fun S t => by simp [incidence]
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k t ht => ?_, fun k t ht => ?_, ?_, continuousOn_const⟩
  · have hpos : 0 < ((k : ℝ) + 1) * p.τ := by have := hp.τ_pos; positivity
    refine (hu.pulsed.left k).congr_of_eventuallyEq
      ((heq _ hpos).filter_mono nhdsWithin_le_nhds) ?_
    simp [periodicSusceptible, max_eq_left hpos.le]
  · have hk0 : 0 ≤ (k : ℝ) * p.τ := by have := hp.τ_pos; positivity
    have hval : p.periodicSusceptible (max ((k : ℝ) * p.τ) 0) =
        periodicSolution p.μ p.μ p.θ p.τ (k * p.τ) := by
      simp [periodicSusceptible, max_eq_left hk0]
    simp only [hval]
    refine (hu.pulsed.jump k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [periodicSusceptible, max_eq_left (hk0.trans (le_of_lt (mem_Ioi.mp ht)))]
  · have htpos : 0 < t := lt_of_le_of_lt (by have := hp.τ_pos; positivity) ht.1
    rw [hinc, sub_zero]
    refine ((hu.hasDerivAt k t ht).congr_of_eventuallyEq (heq t htpos)).congr_deriv ?_
    simp [periodicSusceptible, max_eq_left htpos.le]
  · rw [hinc, sub_zero]; exact hasDerivAt_const t 0
  · refine (continuousOn_const (c := p.periodicSusceptible 0)).congr fun t ht => ?_
    simp [max_eq_right ht.2]

/-- **Corollary 1, threshold.** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a
delay kernel on `[0, h]`), if `R₀ ≤ 1`, then `R* < 1`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Corollary 1. -/
theorem eradicationNumber_lt_one_of_R₀_le_one (hp : p.Admissible) (hR : p.R₀ ≤ 1) :
    p.eradicationNumber < 1 := by
  have hD := denom_pos' hp
  have he := exp_pos (-p.μ * p.τ)
  have hlt : (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) < 1 := by
    rw [div_lt_one hD]; nlinarith [hp.θ_pos]
  have hnn : 0 ≤ (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) := by
    have : exp (-p.μ * p.τ) < 1 := exp_lt_one_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
    exact div_nonneg (by linarith) hD.le
  rw [eradicationNumber]
  nlinarith [hp.R₀_pos]

private theorem eradicationNumber_eq_div (hp : p.Admissible) :
    p.eradicationNumber =
      p.R₀ * (exp (p.μ * p.τ) - 1) / (exp (p.μ * p.τ) - 1 + p.θ) := by
  have hX : 1 < exp (p.μ * p.τ) := one_lt_exp_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
  have hD := denom_pos' hp
  have hE : exp (-p.μ * p.τ) = (exp (p.μ * p.τ))⁻¹ := by rw [← exp_neg]; ring_nf
  rw [eradicationNumber, hE]
  have h2 : exp (p.μ * p.τ) - 1 + p.θ ≠ 0 := by linarith [hp.θ_pos]
  have h3 : exp (p.μ * p.τ) ≠ 0 := (exp_pos _).ne'
  rw [hE] at hD
  have : (1 - (exp (p.μ * p.τ))⁻¹) / (1 - (1 - p.θ) * (exp (p.μ * p.τ))⁻¹) =
      (exp (p.μ * p.τ) - 1) / (exp (p.μ * p.τ) - 1 + p.θ) := by
    rw [div_eq_div_iff hD.ne' h2]; field_simp; ring
  rw [this]; ring

/-- **Corollary 2, threshold in the vaccinated fraction.** For admissible parameters
(`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on `[0, h]`), `R* < 1` if and only if
`θ > θ* = (R₀ - 1)(e^{μτ} - 1)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (24) and Corollary 2. -/
theorem eradicationNumber_lt_one_iff_eradicationFraction_lt (hp : p.Admissible) :
    p.eradicationNumber < 1 ↔ p.eradicationFraction < p.θ := by
  have hX : 1 < exp (p.μ * p.τ) := one_lt_exp_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
  rw [eradicationNumber_eq_div hp, div_lt_one (by linarith [hp.θ_pos]), eradicationFraction]
  constructor <;> intro h <;> nlinarith

/-- **Corollary 2, threshold in the pulse period.** For admissible parameters (`μ, R₀, h, τ > 0`,
`0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `R₀ > 1`, `R* < 1` if and only if
`τ < τ_* = (1/μ) ln(1 + θ / (R₀ - 1))`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (24) and Corollary 2. -/
theorem eradicationNumber_lt_one_iff_lt_eradicationPeriod (hp : p.Admissible) (hR : 1 < p.R₀) :
    p.eradicationNumber < 1 ↔ p.τ < p.eradicationPeriod := by
  have hR1 : 0 < p.R₀ - 1 := by linarith
  have hY : 0 < 1 + p.θ / (p.R₀ - 1) := by have := hp.θ_pos; positivity
  rw [eradicationNumber_lt_one_iff_eradicationFraction_lt hp, eradicationFraction,
    eradicationPeriod, one_div, ← div_eq_inv_mul, lt_div_iff₀' hp.μ_pos, lt_log_iff_exp_lt hY,
    ← sub_lt_iff_lt_add', lt_div_iff₀ hR1, mul_comm]

/-- **The persistence number is below the eradication number.** For admissible parameters
(`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on `[0, h]`), `R_* < R*`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorems 1 and 2. -/
theorem persistenceNumber_lt_eradicationNumber (hp : p.Admissible) :
    p.persistenceNumber < p.eradicationNumber := by
  have hpos : 0 < p.eradicationNumber := by
    rw [eradicationNumber_eq_div hp]
    have hX : 1 < exp (p.μ * p.τ) := one_lt_exp_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
    have hR0 := hp.R₀_pos; have hθ := hp.θ_pos
    exact div_pos (mul_pos hR0 (by linarith)) (by linarith)
  have he : exp (-p.μ * p.h) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hp.μ_pos, hp.h_pos])
  have hc : (1 - p.θ) * exp (-p.μ * p.h) < 1 := by
    calc (1 - p.θ) * exp (-p.μ * p.h) ≤ (1 - p.θ) * 1 :=
          mul_le_mul_of_nonneg_left he (by linarith [hp.θ_lt_one])
      _ < 1 := by linarith [hp.θ_pos]
  rw [persistenceNumber]
  nlinarith

/-- **Corollary 3, threshold in the vaccinated fraction.** For admissible parameters
(`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on `[0, h]`), `R_* > 1` if and only if
`θ < θ_* = (R₀ e^{-μh} - 1)(e^{μτ} - 1) / (R₀ e^{-μh} (e^{μτ} - 1) + 1)`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (26) and Corollary 3. -/
theorem one_lt_persistenceNumber_iff_lt_endemicFraction (hp : p.Admissible) :
    1 < p.persistenceNumber ↔ p.θ < p.endemicFraction := by
  have hX : 1 < exp (p.μ * p.τ) := one_lt_exp_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
  set A := p.R₀ * exp (-p.μ * p.h) with hA
  have hA0 : 0 < A := mul_pos hp.R₀_pos (exp_pos _)
  have hden : 0 < A * (exp (p.μ * p.τ) - 1) + 1 := by nlinarith
  have hden2 : 0 < exp (p.μ * p.τ) - 1 + p.θ := by linarith [hp.θ_pos]
  have hP : p.persistenceNumber =
      (1 - p.θ) * A * (exp (p.μ * p.τ) - 1) / (exp (p.μ * p.τ) - 1 + p.θ) := by
    rw [persistenceNumber, eradicationNumber_eq_div hp, hA]; ring
  rw [hP, one_lt_div hden2, endemicFraction, ← hA, lt_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- **Corollary 4, threshold in the pulse period.** For admissible parameters (`μ, R₀, h, τ > 0`,
`0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `R₀ e^{-μh} (1 - θ) > 1`, `R_* > 1` if and only if
`τ > τ^* = (1/μ) ln(1 + θ / (R₀ e^{-μh} (1 - θ) - 1))`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (26) and Corollary 4. -/
theorem one_lt_persistenceNumber_iff_endemicPeriod_lt (hp : p.Admissible)
    (hA : 1 < p.R₀ * exp (-p.μ * p.h) * (1 - p.θ)) :
    1 < p.persistenceNumber ↔ p.endemicPeriod < p.τ := by
  have hX : 1 < exp (p.μ * p.τ) := one_lt_exp_iff.mpr (by nlinarith [hp.μ_pos, hp.τ_pos])
  set B := p.R₀ * exp (-p.μ * p.h) * (1 - p.θ) with hB
  have hB1 : 0 < B - 1 := by linarith
  have hden2 : 0 < exp (p.μ * p.τ) - 1 + p.θ := by linarith [hp.θ_pos]
  have hY : 0 < 1 + p.θ / (B - 1) := by have := hp.θ_pos; positivity
  have hP : p.persistenceNumber = B * (exp (p.μ * p.τ) - 1) / (exp (p.μ * p.τ) - 1 + p.θ) := by
    rw [persistenceNumber, eradicationNumber_eq_div hp, hB]; ring
  rw [hP, one_lt_div hden2, endemicPeriod, ← hB, one_div, ← div_eq_inv_mul,
    div_lt_iff₀' hp.μ_pos, log_lt_iff_lt_exp hY]
  have hiff : 1 + p.θ / (B - 1) < exp (p.μ * p.τ) ↔ p.θ < (exp (p.μ * p.τ) - 1) * (B - 1) := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hB1]
  rw [hiff]
  constructor <;> intro h <;> nlinarith

/-- **Corollary 5, threshold in the maximal delay.** For admissible parameters (`μ, R₀, h, τ > 0`,
`0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `(1 - θ) R* > 1`, `R_* > 1` if and only if
`h < h_* = (1/μ) ln(R₀ (1 - θ)(1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ}))`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Eq. (26) and Corollary 5. -/
theorem one_lt_persistenceNumber_iff_lt_endemicDelay (hp : p.Admissible)
    (hR : 1 < (1 - p.θ) * p.eradicationNumber) :
    1 < p.persistenceNumber ↔ p.h < p.endemicDelay := by
  have hY : p.R₀ * (1 - p.θ) * (1 - exp (-p.μ * p.τ)) / (1 - (1 - p.θ) * exp (-p.μ * p.τ)) =
      (1 - p.θ) * p.eradicationNumber := by
    rw [eradicationNumber]; ring
  have hpos : 0 < (1 - p.θ) * p.eradicationNumber := by linarith
  rw [endemicDelay, hY, one_div, ← div_eq_inv_mul, lt_div_iff₀' hp.μ_pos,
    lt_log_iff_exp_lt hpos, persistenceNumber]
  have he : (1 - p.θ) * exp (-p.μ * p.h) * p.eradicationNumber =
      (1 - p.θ) * p.eradicationNumber / exp (p.μ * p.h) := by
    rw [neg_mul, exp_neg]; ring
  rw [he, one_lt_div (exp_pos _)]

private theorem tendsto_mul_exp (C b t₁ : ℝ) (hb : 0 < b) :
    Tendsto (fun t => C * exp (-b * (t - t₁))) atTop (𝓝 0) := by
  have : Tendsto (fun t : ℝ => -b * (t - t₁)) atTop atBot :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (by linarith)
  simpa using (tendsto_exp_atBot.comp this).const_mul C

private theorem tendsto_zero_of_le_of_ge {g : ℝ → ℝ} (h₁ : ∀ ε > 0, ∀ᶠ t in atTop, g t ≤ ε)
    (h₂ : ∀ ε > 0, ∀ᶠ t in atTop, -ε ≤ g t) : Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h₁ (ε / 2) (by linarith), h₂ (ε / 2) (by linarith)] with t ht1 ht2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

-- The incidence of a nonnegative solution is bounded by the delayed infected integral.
private theorem incidence_le (hp : p.Admissible) {S I : ℝ → ℝ} {t c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ s ∈ Icc 0 p.h, 0 ≤ S (t - s) ∧ S (t - s) ≤ c) (hI : ∀ s ∈ Icc 0 p.h, 0 ≤ I (t - s))
    (hIc : ContinuousOn (fun s => I (t - s)) (uIcc 0 p.h)) :
    p.incidence S I t ≤ p.R₀ * c * ∫ s in 0..p.h, p.f s * I (t - s) := by
  have hf := hp.kernel
  rw [incidence, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp.R₀_pos.le
  by_cases hint : IntervalIntegrable (fun s => p.f s * S (t - s) * I (t - s) * exp (-p.μ * s))
    volume 0 p.h
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hp.h_pos.le hint
      ((hf.intervalIntegrable.mul_continuousOn hIc).const_mul c) fun s hs => ?_
    have hfs := hf.nonneg s hs
    have he : exp (-p.μ * s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hp.μ_pos, hs.1])
    have he0 := (exp_pos (-p.μ * s)).le
    obtain ⟨h1, h2⟩ := hS s hs
    have h3 := hI s hs
    calc p.f s * S (t - s) * I (t - s) * exp (-p.μ * s) ≤ p.f s * c * I (t - s) * 1 := by
          gcongr
      _ = c * (p.f s * I (t - s)) := by ring
  · rw [intervalIntegral.integral_undef hint]
    refine mul_nonneg hc (intervalIntegral.integral_nonneg hp.h_pos.le fun s hs => ?_)
    exact mul_nonneg (hf.nonneg s hs) (hI s hs)

private theorem integral_le_of_le (hp : p.Admissible) {y : ℝ → ℝ} {K : ℝ}
    (hy : ContinuousOn y (uIcc 0 p.h)) (hle : ∀ s ∈ Icc 0 p.h, y s ≤ K) :
    ∫ s in 0..p.h, p.f s * y s ≤ K := by
  have hf := hp.kernel
  calc ∫ s in 0..p.h, p.f s * y s ≤ ∫ s in 0..p.h, p.f s * K :=
        intervalIntegral.integral_mono_on hp.h_pos.le (hf.intervalIntegrable.mul_continuousOn hy)
          (hf.intervalIntegrable.mul_const K)
          (fun s hs => mul_le_mul_of_nonneg_left (hle s hs) (hf.nonneg s hs))
    _ = K := by rw [intervalIntegral.integral_mul_const, hf.integral_eq_one, one_mul]

/-- **Theorem 1.** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on
`[0, h]`), if `R* < 1`, every solution that stays nonnegative on `[-h, ∞)` approaches the
infection-free periodic solution: `S(t) - S̃ₑ(t) → 0` and `I(t) → 0`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorem 1, and the Appendix. -/
theorem tendsto_of_eradicationNumber_lt_one (hp : p.Admissible) {S I : ℝ → ℝ}
    (hsol : p.IsSolution S I) (hS : ∀ t, -p.h ≤ t → 0 ≤ S t) (hI : ∀ t, -p.h ≤ t → 0 ≤ I t)
    (hR : p.eradicationNumber < 1) :
    Tendsto (fun t => S t - p.periodicSusceptible t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) := by
  have hμ := hp.μ_pos; have hR₀ := hp.R₀_pos; have hh := hp.h_pos
  have hθ0 := hp.θ_pos; have hθ1 := hp.θ_lt_one; have hτ := hp.τ_pos
  have hf := hp.kernel
  set M := periodicMax p.μ p.μ p.θ p.τ with hMdef
  have hRM : p.eradicationNumber = p.R₀ * M := by
    rw [hMdef, periodicMax, div_self hμ.ne', one_mul]; rfl
  have hM1 : M ≤ 1 := by
    have := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicMax_le hμ.le hμ hτ hθ0.le
    rwa [div_self hμ.ne'] at this
  have hSe_le : ∀ t, p.periodicSusceptible t ≤ M := fun t =>
    MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_le_periodicMax hμ.le hμ hτ hθ0.le t
  have hSe_nn : ∀ t, 0 ≤ p.periodicSusceptible t := fun t =>
    (MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_pos hμ hμ hτ hθ0.le hθ1 t).le
  have hpiece_pos : ∀ k : ℕ, ∀ t ∈ Ioo (k * p.τ) ((k + 1) * p.τ), 0 < t := fun k t ht =>
    lt_of_le_of_lt (by positivity) ht.1
  have hIcont : ∀ x, -p.h < x → ContinuousAt I x := fun x hx =>
    hsol.continuousOn_I.continuousAt (Ici_mem_nhds hx)
  have hIwin : ∀ t, 0 ≤ t → ContinuousOn (fun s => I (t - s)) (uIcc 0 p.h) := by
    intro t ht
    refine hsol.continuousOn_I.comp (by fun_prop) fun s hs => ?_
    rw [uIcc_of_le hh.le] at hs
    simp only [mem_Ici]; linarith [hs.2]
  -- the incidence is nonnegative
  have hinc0 : ∀ t, 0 ≤ t → 0 ≤ p.incidence S I t := by
    intro t ht
    refine mul_nonneg hR₀.le (intervalIntegral.integral_nonneg hh.le fun s hs => ?_)
    have := hf.nonneg s hs
    have := hS (t - s) (by linarith [hs.2])
    have := hI (t - s) (by linarith [hs.2])
    positivity
  -- Step 1: `S ≤ S̃ₑ` up to an exponentially small term
  set CA := max (S 0 - p.periodicSusceptible 0) 0
  have hA : ∀ t, 0 ≤ t → S t - p.periodicSusceptible t ≤ CA * exp (-p.μ * t) := by
    intro t ht
    have := MathlibExt.Analysis.ODE.ImpulsiveLinear.sub_periodicSolution_le (a := p.μ)
      (x' := fun t => p.μ - p.incidence S I t - p.μ * S t) hμ hτ hθ0.le hθ1.le 0 hsol.pulsed
      (fun k _ => hsol.hasDerivAt_S k)
      (fun k _ t ht => by have := hinc0 t (hpiece_pos k t ht).le; linarith) t (by simpa using ht)
    simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at this
    exact this
  have hCA : 0 ≤ CA := le_max_right _ _
  have hS_le : ∀ t, 0 ≤ t → S t ≤ M + CA := by
    intro t ht
    have h1 := hA t ht
    have h2 : CA * exp (-p.μ * t) ≤ CA :=
      mul_le_of_le_one_right hCA (exp_le_one_iff.mpr (by nlinarith))
    linarith [hSe_le t]
  -- Step 2: `I` is bounded on `[-h, ∞)`
  set m := min p.μ 1
  have hm : 0 < m := lt_min hμ one_pos
  set K := p.μ / m
  have hmK : m * K = p.μ := mul_div_cancel₀ _ hm.ne'
  have hB0 := MathlibExt.Analysis.ODE.ImpulsiveLinear.le_max_mul_exp_of_pulses
    (g := fun t => S t + I t - K)
    (g' := fun t => (p.μ - p.incidence S I t - p.μ * S t) + (p.incidence S I t - I t))
    (r := fun k => (1 - p.θ) * S (k * p.τ) + I (k * p.τ) - K) (b := m) hτ 0
    (fun k _ t ht => ((hsol.hasDerivAt_S k t ht).add (hsol.hasDerivAt_I k t ht)).sub_const K)
    (fun k _ t ht => by
      have ht0 := (hpiece_pos k t ht).le
      have h1 := hS t (by linarith); have h2 := hI t (by linarith)
      have h3 : m ≤ p.μ := min_le_left _ _
      have h4 : m ≤ 1 := min_le_right _ _
      nlinarith)
    (fun k _ => ((hsol.pulsed.left k).add (hIcont _ (by
      have : 0 < ((k : ℝ) + 1) * p.τ := by positivity
      linarith)).continuousWithinAt).sub continuousWithinAt_const)
    (fun k _ => ((hsol.pulsed.jump k).add ((hIcont _ (by
      have : 0 ≤ (k : ℝ) * p.τ := by positivity
      linarith)).tendsto.mono_left nhdsWithin_le_nhds)).sub_const K)
    (fun k _ => by
      have := hS (k * p.τ) (by have : 0 ≤ (k : ℝ) * p.τ := by positivity
                               linarith)
      refine le_trans ?_ (le_max_left _ _)
      nlinarith)
  set CB := max (S 0 + I 0 - K) 0
  obtain ⟨s₀, -, hmax⟩ := (isCompact_Icc (a := -p.h) (b := 0)).exists_isMaxOn
    ⟨0, by linarith, le_rfl⟩ (hsol.continuousOn_I.mono Icc_subset_Ici_self)
  set BI := max (I s₀) (K + CB)
  have hIB : ∀ t, -p.h ≤ t → I t ≤ BI := by
    intro t ht
    rcases le_total t 0 with ht0 | ht0
    · exact (hmax ⟨ht, ht0⟩).trans (le_max_left _ _)
    · have h1 := hB0 t (by simpa using ht0)
      simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at h1
      have h2 : max (S 0 + I 0 - K) 0 * exp (-m * t) ≤ CB :=
        mul_le_of_le_one_right (le_max_right _ _) (exp_le_one_iff.mpr (by nlinarith))
      have h3 := hS t (by linarith)
      exact le_trans (by linarith) (le_max_right _ _)
  -- Step 3: eventually `S ≤ max S̃ₑ + ε₀` with `R₀ (max S̃ₑ + ε₀) < 1`
  have hRM1 : p.R₀ * M < 1 := hRM ▸ hR
  set ε₀ := (1 - p.R₀ * M) / (2 * p.R₀)
  have hε₀ : 0 < ε₀ := div_pos (by linarith) (by positivity)
  have hc1 : p.R₀ * (M + ε₀) < 1 := by
    have : p.R₀ * ε₀ = (1 - p.R₀ * M) / 2 := by simp only [ε₀]; field_simp
    nlinarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_mul_exp CA p.μ 0 hμ).eventually (gt_mem_nhds hε₀))
  set T₁' := max T₁ 0
  have hST : ∀ t, T₁' ≤ t → S t ≤ M + ε₀ := by
    intro t ht
    have h1 := hA t (le_trans (le_max_right _ _) ht)
    have h2 := hT₁ t (le_trans (le_max_left _ _) ht)
    simp only [sub_zero] at h2
    linarith [hSe_le t]
  -- Step 4: `I → 0`
  have hIε : ∀ ε > 0, ∀ᶠ t in atTop, I t ≤ ε := by
    have hT0 : 0 ≤ T₁' := le_max_right _ _
    refine MathlibExt.Analysis.ODE.DistributedDelayLinear.eventually_le_of_le_delay
      (a₁ := 1) (a₂ := p.R₀ * (M + ε₀)) (t₀ := T₁' + p.h) (τ := p.τ) (B := BI)
      (y' := fun t => p.incidence S I t - I t) one_pos
      (by have : 0 ≤ M := (hSe_nn 0).trans (hSe_le 0)
          positivity) hc1 hh hτ hf
      (hsol.continuousOn_I.mono (Ici_subset_Ici.mpr (by linarith)))
      (fun t ht => hIB t (by linarith)) (fun k t ht _ => hsol.hasDerivAt_I k t ht)
      (fun k t ht ht₀ => ?_)
    have h1 := incidence_le hp (S := S) (I := I) (t := t) (c := M + ε₀)
      (by have : 0 ≤ M := (hSe_nn 0).trans (hSe_le 0)
          positivity)
      (fun s hs => ⟨hS _ (by linarith [hs.2]), hST _ (by linarith [hs.2])⟩)
      (fun s hs => hI _ (by linarith [hs.2])) (hIwin t (by linarith))
    linarith
  have hI0 : Tendsto I atTop (𝓝 0) := tendsto_zero_of_le_of_ge hIε fun ε hε => by
    filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [hI t (by linarith)]
  refine ⟨tendsto_zero_of_le_of_ge (fun ε hε => ?_) (fun ε hε => ?_), hI0⟩
  · -- upper bound from Step 1
    filter_upwards [(tendsto_mul_exp CA p.μ 0 hμ).eventually (gt_mem_nhds hε),
      eventually_ge_atTop 0] with t h1 ht
    have := hA t ht
    simp only [sub_zero] at h1
    linarith
  · -- lower bound: once `I ≤ ε₁`, `S' ≥ (μ - δ) - μ S` with `δ = R₀ (M + CA) ε₁`
    set L := p.R₀ * (M + CA)
    have hL : 0 ≤ L := by
      have : 0 ≤ M := (hSe_nn 0).trans (hSe_le 0)
      positivity
    set ε₁ := ε * p.μ / (2 * (L + 1))
    have hε₁ : 0 < ε₁ := by positivity
    set δ := L * ε₁
    have hδ : δ / p.μ ≤ ε / 2 := by
      rw [div_le_iff₀ hμ]
      have : δ ≤ (L + 1) * ε₁ := by simp only [δ]; nlinarith
      have h2 : (L + 1) * ε₁ = ε / 2 * p.μ := by simp only [ε₁]; field_simp
      linarith
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hIε ε₁ hε₁)
    set k₀ : ℕ := ⌈(max T₂ 0 + p.h) / p.τ⌉₊
    have hk₀ : max T₂ 0 + p.h ≤ k₀ * p.τ := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil ((max T₂ 0 + p.h) / p.τ)) hτ.le
      rwa [div_mul_cancel₀ _ hτ.ne'] at this
    have hlow := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_sub_le
      (a := p.μ - δ) (x' := fun t => p.μ - p.incidence S I t - p.μ * S t) hμ hτ hθ0.le hθ1.le
      k₀ hsol.pulsed (fun k _ => hsol.hasDerivAt_S k) (fun k hk t ht => by
        have hkt : (k₀ : ℝ) * p.τ ≤ k * p.τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
        have htT : max T₂ 0 + p.h < t := by linarith [ht.1]
        have h1 := incidence_le hp (S := S) (I := I) (t := t) (c := M + CA)
          (by have : 0 ≤ M := (hSe_nn 0).trans (hSe_le 0)
              positivity)
          (fun s hs => ⟨hS _ (by linarith [hs.2, le_max_right T₂ 0]),
            hS_le _ (by linarith [hs.2, le_max_right T₂ 0])⟩)
          (fun s hs => hI _ (by linarith [hs.2, le_max_right T₂ 0]))
          (hIwin t (by linarith [le_max_right T₂ 0]))
        have h2 : ∫ s in 0..p.h, p.f s * I (t - s) ≤ ε₁ :=
          integral_le_of_le hp (y := fun s => I (t - s)) (hIwin t (by
            linarith [le_max_right T₂ 0])) fun s hs => hT₂ _ (by
              linarith [hs.2, le_max_left T₂ 0])
        have h3 : p.R₀ * (M + CA) * ∫ s in 0..p.h, p.f s * I (t - s) ≤ δ :=
          mul_le_mul_of_nonneg_left h2 hL
        linarith)
    have hscale : ∀ t, periodicSolution (p.μ - δ) p.μ p.θ p.τ t =
        p.periodicSusceptible t - δ / p.μ * p.periodicSusceptible t := by
      intro t
      have := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_const_mul
        ((p.μ - δ) / p.μ) p.μ p.μ p.θ p.τ t
      rw [div_mul_cancel₀ _ hμ.ne'] at this
      rw [this, periodicSusceptible, sub_div, div_self hμ.ne']; ring
    set C₂ := max (periodicSolution (p.μ - δ) p.μ p.θ p.τ (k₀ * p.τ) - S (k₀ * p.τ)) 0
    filter_upwards [(tendsto_mul_exp C₂ p.μ (k₀ * p.τ) hμ).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)), eventually_ge_atTop ((k₀ : ℝ) * p.τ)]
      with t h1 ht
    have h2 := hlow t ht
    rw [hscale] at h2
    have h3 : δ / p.μ * p.periodicSusceptible t ≤ ε / 2 := by
      calc δ / p.μ * p.periodicSusceptible t ≤ δ / p.μ * 1 :=
            mul_le_mul_of_nonneg_left ((hSe_le t).trans hM1) (by positivity)
        _ ≤ ε / 2 := by rw [mul_one]; exact hδ
    linarith

/-- **Susceptibles stay away from zero when `μ > R₀`.** For admissible parameters
(`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `R₀ < μ`, every solution with
`0 ≤ S, I ≤ 1` on `[-h, ∞)` eventually satisfies `S(t) ≥ p₀ - ε` for every `ε > 0`, where
`p₀ = ((μ - R₀) / μ) (1 - θ)(1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ}) > 0`
(`fixedPoint (μ - R₀) μ θ τ`, the post-pulse value of the periodic solution of
`S' = (μ - R₀) - μ S`).

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Appendix, proof of Theorem 3 (Eqs. (A.23) and (A.24)). -/
theorem eventually_fixedPoint_sub_le (hp : p.Admissible) {S I : ℝ → ℝ} (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → 0 ≤ S t ∧ S t ≤ 1) (hI : ∀ t, -p.h ≤ t → 0 ≤ I t ∧ I t ≤ 1)
    (hμR : p.R₀ < p.μ) {ε : ℝ} (hε : 0 < ε) :
    0 < fixedPoint (p.μ - p.R₀) p.μ p.θ p.τ ∧
      ∀ᶠ t in atTop, fixedPoint (p.μ - p.R₀) p.μ p.θ p.τ - ε ≤ S t := by
  have hμ := hp.μ_pos; have hh := hp.h_pos; have hτ := hp.τ_pos
  have hθ0 := hp.θ_pos; have hθ1 := hp.θ_lt_one
  have hD := denom_pos' hp
  refine ⟨?_, ?_⟩
  · have he : exp (-p.μ * p.τ) < 1 := exp_lt_one_iff.mpr (by nlinarith)
    have h1 : 0 < p.μ - p.R₀ := by linarith
    have h2 : 0 < 1 - exp (-p.μ * p.τ) := by linarith
    have h3 : 0 < 1 - p.θ := by linarith
    rw [fixedPoint]
    positivity
  have hpiece_pos : ∀ k : ℕ, ∀ t ∈ Ioo (k * p.τ) ((k + 1) * p.τ), 0 < t := fun k t ht =>
    lt_of_le_of_lt (by positivity) ht.1
  have hIwin : ∀ t, 0 ≤ t → ContinuousOn (fun s => I (t - s)) (uIcc 0 p.h) := by
    intro t ht
    refine hsol.continuousOn_I.comp (by fun_prop) fun s hs => ?_
    rw [uIcc_of_le hh.le] at hs
    simp only [mem_Ici]; linarith [hs.2]
  have hlow := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_sub_le
    (a := p.μ - p.R₀) (x' := fun t => p.μ - p.incidence S I t - p.μ * S t) hμ hτ hθ0.le hθ1.le
    0 hsol.pulsed (fun k _ => hsol.hasDerivAt_S k) (fun k _ t ht => by
      have ht0 := (hpiece_pos k t ht).le
      have h1 := incidence_le hp (S := S) (I := I) (t := t) (c := 1) zero_le_one
        (fun s hs => hS _ (by linarith [hs.2])) (fun s hs => (hI _ (by linarith [hs.2])).1)
        (hIwin t ht0)
      have h2 : ∫ s in 0..p.h, p.f s * I (t - s) ≤ 1 :=
        integral_le_of_le hp (y := fun s => I (t - s)) (hIwin t ht0)
          fun s hs => (hI _ (by linarith [hs.2])).2
      have h3 := mul_le_mul_of_nonneg_left h2 hp.R₀_pos.le
      simp only [mul_one] at h1 h3
      linarith)
  set C := max (periodicSolution (p.μ - p.R₀) p.μ p.θ p.τ 0 - S 0) 0
  filter_upwards [(tendsto_mul_exp C p.μ 0 hμ).eventually (gt_mem_nhds hε),
    eventually_ge_atTop 0] with t h1 ht
  have h2 := hlow t (by simpa using ht)
  simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at h1 h2
  have h3 := MathlibExt.Analysis.ODE.ImpulsiveLinear.fixedPoint_le_periodicSolution
    (a := p.μ - p.R₀) (by linarith) hμ hτ hθ0.le t
  linarith

/-- **Corollary 1.** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel
on `[0, h]`), if `R₀ ≤ 1`, every solution that stays nonnegative on `[-h, ∞)` approaches the
infection-free periodic solution.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Corollary 1. -/
theorem tendsto_of_R₀_le_one (hp : p.Admissible) {S I : ℝ → ℝ} (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → 0 ≤ S t) (hI : ∀ t, -p.h ≤ t → 0 ≤ I t) (hR : p.R₀ ≤ 1) :
    Tendsto (fun t => S t - p.periodicSusceptible t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) :=
  tendsto_of_eradicationNumber_lt_one hp hsol hS hI (eradicationNumber_lt_one_of_R₀_le_one hp hR)

/-- **Corollary 2, vaccinated fraction.** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`,
`f` a delay kernel on `[0, h]`), if `θ > θ*`, every solution that stays nonnegative on `[-h, ∞)`
approaches the infection-free periodic solution.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Corollary 2. -/
theorem tendsto_of_eradicationFraction_lt (hp : p.Admissible) {S I : ℝ → ℝ}
    (hsol : p.IsSolution S I) (hS : ∀ t, -p.h ≤ t → 0 ≤ S t) (hI : ∀ t, -p.h ≤ t → 0 ≤ I t)
    (hθ : p.eradicationFraction < p.θ) :
    Tendsto (fun t => S t - p.periodicSusceptible t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) :=
  tendsto_of_eradicationNumber_lt_one hp hsol hS hI
    ((eradicationNumber_lt_one_iff_eradicationFraction_lt hp).mpr hθ)

/-- **Corollary 2, pulse period.** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a
delay kernel on `[0, h]`), if `R₀ > 1` and `τ < τ_*`, every solution that stays nonnegative on
`[-h, ∞)` approaches the infection-free periodic solution.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Corollary 2. -/
theorem tendsto_of_lt_eradicationPeriod (hp : p.Admissible) {S I : ℝ → ℝ}
    (hsol : p.IsSolution S I) (hS : ∀ t, -p.h ≤ t → 0 ≤ S t) (hI : ∀ t, -p.h ≤ t → 0 ≤ I t)
    (hR : 1 < p.R₀) (hτ : p.τ < p.eradicationPeriod) :
    Tendsto (fun t => S t - p.periodicSusceptible t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) :=
  tendsto_of_eradicationNumber_lt_one hp hsol hS hI
    ((eradicationNumber_lt_one_iff_lt_eradicationPeriod hp hR).mpr hτ)

end Params

end Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
