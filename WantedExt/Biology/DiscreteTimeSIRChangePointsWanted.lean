/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import MathlibExt.Probability.Distributions.StudentT
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace WantedExt.Biology.DiscreteTimeSIRChangePointsWanted

/-- Transmission regimes and parameters estimated from daily reports, with time in days. -/
structure Params (n : ℕ) where
  rates : Fin (n + 1) → ℝ
  times : Fin n → ℝ
  durations : Fin n → ℝ
  recovery : ℝ
  delay : ℝ
  noise : ℝ
  infected0 : ℝ
  weekend : ℝ
  phase : ℝ

/-- Progress through a linear transition window centered at `center`. -/
noncomputable def ramp (center duration t : ℝ) : ℝ :=
  max 0 (min 1 ((t - (center - duration / 2)) / duration))

/-- Superposition of centered linear changes, including when transition windows overlap. -/
noncomputable def transmission (n : ℕ) (p : Params n) (t : ℝ) : ℝ :=
  p.rates 0 + ∑ i, (p.rates i.succ - p.rates i.castSucc) *
    ramp (p.times i) (p.durations i) t

/-- Initial compartment counts in a closed population and epidemiological parameters. -/
structure Input where
  changes : ℕ
  params : Params changes
  population : ℝ
  susceptible0 : ℝ
  recovered0 : ℝ
  population_pos : 0 < population
  initial_nonneg : 0 ≤ susceptible0 ∧ 0 ≤ params.infected0 ∧ 0 ≤ recovered0
  initial_total : susceptible0 + params.infected0 + recovered0 = population
  rates_pos : ∀ i, 0 < params.rates i
  times_ordered : StrictMono params.times
  durations_pos : ∀ i, 0 < params.durations i
  transmission_pos : ∀ t, 0 < transmission changes params t
  recovery_pos : 0 < params.recovery
  delay_nonneg : 0 ≤ params.delay
  noise_pos : 0 < params.noise
  weekend_mem : params.weekend ∈ Set.Icc (0 : ℝ) 1

/-- The weekly reporting multiplier `1 - f(t)`. -/
noncomputable def weekly (a : Input) (t : ℝ) : ℝ :=
  1 - (1 - a.params.weekend) *
    (1 - |sin (π / 7 * t - a.params.phase / 2)|)

/-- Linear interpolation of incidence recorded on days `k + 1`. Before day `1`, the first
simulated incidence is held constant; no independent prehistory is supplied. -/
noncomputable def dailyAt (daily : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then daily 0 else
    let k := Nat.floor (t - 1)
    let weight := t - 1 - (k : ℝ)
    (1 - weight) * daily k + weight * daily (k + 1)

/-- Observations start on day `start + 1`. -/
def observationDay (start i : ℕ) : ℝ :=
  (start + i + 1 : ℕ)

/-- The affine image of the existing standardized Student law with four degrees of freedom. -/
noncomputable def studentTReportLaw (mean scale : ℝ) : Measure ℝ :=
  (studentTMeasure 4).map (fun z => mean + scale * z)

/-- The Student-`t₄` report density for positive modeled reports and positive noise. -/
noncomputable def reportLikelihood (mean noise observation : ℝ) : ℝ≥0∞ :=
  if 0 < mean ∧ 0 < noise then
    ENNReal.ofReal (3 / (8 * (noise * sqrt mean)) *
      (1 + ((observation - mean) / (noise * sqrt mean)) ^ 2 / 4) ^ (-(5 : ℝ) / 2))
  else 0

/-- The product likelihood for the observation window beginning on day `start + 1`. -/
noncomputable def windowLikelihood (reports : Input → ℝ → ℝ) (a : Input)
    (start m : ℕ) (observed : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin m, reportLikelihood (reports a (observationDay start i.val))
    a.params.noise (observed i)

/-- Discrete SIR dynamics, their continuous constant-rate prerequisite, delayed reporting,
and the observation and inference laws. `incidence a k` is the new incidence on day `k + 1`. -/
structure Model where
  susceptible : Input → ℕ → ℝ
  infected : Input → ℕ → ℝ
  recovered : Input → ℕ → ℝ
  incidence : Input → ℕ → ℝ
  removals : Input → ℕ → ℝ
  initial : ∀ a, susceptible a 0 = a.susceptible0 ∧
    infected a 0 = a.params.infected0 ∧ recovered a 0 = a.recovered0
  incidence_eq : ∀ a k, incidence a k =
    transmission a.changes a.params k * (susceptible a k / a.population) * infected a k
  removals_eq : ∀ a k, removals a k = a.params.recovery * infected a k
  susceptible_step : ∀ a k, susceptible a (k + 1) = susceptible a k - incidence a k
  recovered_step : ∀ a k, recovered a (k + 1) = recovered a k + removals a k
  infected_step : ∀ a k, infected a (k + 1) = infected a k + incidence a k - removals a k
  closed : ∀ a k, susceptible a k + infected a k + recovered a k = a.population
  baseSusceptible : Input → ℝ → ℝ
  baseInfected : Input → ℝ → ℝ
  baseRecovered : Input → ℝ → ℝ
  base_solution : ∀ a, MathlibExt.Biology.Epidemiology.SIR.IsSolution
    (a.params.rates 0) a.params.recovery a.population
    (baseSusceptible a) (baseInfected a) (baseRecovered a)
  base_initial : ∀ a, baseSusceptible a 0 = a.susceptible0 ∧
    baseInfected a 0 = a.params.infected0 ∧ baseRecovered a 0 = a.recovered0
  linearized_growth : ∀ (a : Input) (f : ℝ → ℝ), a.changes = 0 →
    f 0 = a.params.infected0 →
    (∀ t, 0 ≤ t → HasDerivAt f ((a.params.rates 0 - a.params.recovery) * f t) t) →
    ∀ t, 0 ≤ t →
      f t = a.params.infected0 * exp ((a.params.rates 0 - a.params.recovery) * t) ∧
      (0 < a.params.infected0 →
        (0 < deriv f t ↔ a.params.recovery < a.params.rates 0) ∧
        (deriv f t < 0 ↔ a.params.rates 0 < a.params.recovery))
  unmodulated : Input → ℝ → ℝ
  reports : Input → ℝ → ℝ
  unmodulated_eq : ∀ a t, unmodulated a t = dailyAt (incidence a) (t - a.params.delay)
  reports_eq : ∀ a t, reports a t = weekly a t * unmodulated a t
  delay_locality : ∀ (a b : Input) (cutoff t : ℝ),
    a.population = b.population → a.susceptible0 = b.susceptible0 →
    a.params.infected0 = b.params.infected0 → a.recovered0 = b.recovered0 →
    a.params.recovery = b.params.recovery → a.params.delay = b.params.delay →
    (∀ k : ℕ, (k : ℝ) < cutoff →
      transmission a.changes a.params k = transmission b.changes b.params k) →
    a.params.delay < t → t < cutoff + a.params.delay →
      unmodulated a t = unmodulated b t ∧
      (a.params.weekend = b.params.weekend → a.params.phase = b.params.phase →
        reports a t = reports b t)
  infected_turning : ∀ (a : Input) (cutoff : ℕ),
    (∀ k, cutoff ≤ k → transmission a.changes a.params k < a.params.recovery) →
    (∀ k, cutoff ≤ k → 0 ≤ susceptible a k ∧
      susceptible a k ≤ a.population ∧ 0 < infected a k) →
    ∀ k, cutoff ≤ k → infected a (k + 1) < infected a k
  incidence_turning : ∀ (a : Input) (cutoff : ℕ),
    (∀ k, cutoff ≤ k → transmission a.changes a.params k < a.params.recovery ∧
      transmission a.changes a.params (k + 1) ≤ transmission a.changes a.params k) →
    (∀ k, cutoff ≤ k → 0 < susceptible a k ∧ 0 < infected a k ∧ 0 ≤ recovered a k) →
    (∀ k, cutoff ≤ k → incidence a (k + 1) < incidence a k) ∧
    (∀ s t : ℝ, (cutoff : ℝ) + 1 + a.params.delay ≤ s → s < t →
      unmodulated a t < unmodulated a s)
  local_density : ∀ a t, a.params.delay < t → 0 < reports a t →
    studentTReportLaw (reports a t) (a.params.noise * sqrt (reports a t)) =
      volume.withDensity (reportLikelihood (reports a t) a.params.noise)
  local_variance : ∀ a t, a.params.delay < t → 0 < reports a t →
    variance (fun x : ℝ => x)
      (studentTReportLaw (reports a t) (a.params.noise * sqrt (reports a t))) =
        2 * a.params.noise ^ 2 * reports a t
  observations : (a : Input) → (start m : ℕ) → Measure (Fin m → ℝ)
  observations_eq : ∀ a start m, a.params.delay < observationDay start 0 →
    (∀ i : Fin m, 0 < reports a (observationDay start i.val)) →
    observations a start m = Measure.pi (fun i : Fin m =>
      studentTReportLaw (reports a (observationDay start i.val))
        (a.params.noise * sqrt (reports a (observationDay start i.val))))
  observations_independent : ∀ a start m, a.params.delay < observationDay start 0 →
    (∀ i : Fin m, 0 < reports a (observationDay start i.val)) →
    iIndepFun (fun i : Fin m => fun x : Fin m → ℝ => x i) (observations a start m)
  observations_density : ∀ a start m, a.params.delay < observationDay start 0 →
    (∀ i : Fin m, 0 < reports a (observationDay start i.val)) →
    observations a start m = (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).withDensity
      (windowLikelihood reports a start m)
  posterior : (Θ : Type) → [MeasurableSpace Θ] →
    (Θ → Input) → Measure Θ → (start m : ℕ) → (Fin m → ℝ) → Measure Θ
  posterior_eq : ∀ (Θ : Type) [MeasurableSpace Θ] (parameters : Θ → Input)
    (prior : Measure Θ) (start m : ℕ) (observed : Fin m → ℝ),
    let likelihood := fun θ => windowLikelihood reports (parameters θ) start m observed
    let evidence := ∫⁻ θ, likelihood θ ∂prior
    IsProbabilityMeasure prior →
    (∀ᵐ θ ∂prior, (parameters θ).params.delay < observationDay start 0 ∧
      ∀ i : Fin m, 0 < reports (parameters θ) (observationDay start i.val)) →
    Measurable likelihood → 0 < evidence → evidence ≠ ⊤ →
    posterior Θ parameters prior start m observed =
      prior.withDensity (fun θ => likelihood θ / evidence)
  transient_dip : ∃ a : Input, a.changes = 1 ∧
    (∀ t, a.params.recovery < transmission a.changes a.params t) ∧
    ∃ i : Fin a.changes, a.params.durations i < 1 ∧
      ∃ k : ℕ, ramp (a.params.times i) (a.params.durations i) k = 0 ∧
        ramp (a.params.times i) (a.params.durations i) (k + 1) = 1 ∧
        (∀ j, j ≤ k + 3 →
          0 < susceptible a j ∧ 0 < infected a j ∧ 0 ≤ recovered a j) ∧
        incidence a (k + 1) < incidence a k ∧
        incidence a (k + 1) < incidence a (k + 2)

/-- Construct the discrete-time SIR inference model of Dehning et al.: one-day forward Euler
updates in a closed population, positive transmission regimes joined by centered linear ramps,
real reporting delay, weekly modulation, independent Student-`t₄` observations with location
`C` and scale `σ √C`, and Bayesian updating by their product likelihood.
Transmission is sampled at each Euler interval's left endpoint; `incidence a k` represents
`I^{new}_{k+1}`. Overlapping ramps are superposed. Fractional delayed times use `dailyAt`'s
linear interpolation, holding the first simulated incidence constant before day `1`.
All observation laws and posterior factors use days `start + i + 1 > D`; for estimated delays,
the start condition holds for prior-almost-every parameter. No observation uses free prehistory.

The continuous constant-rate base reuses `SIR.IsSolution`. In a single regime, every trajectory
solving the linearized equation with the given initial value has the stated exponential form
and derivative signs. Delay locality follows from equal initial data, recovery and transmission
histories; equality of modulated reports also requires equal weekly parameters. Subcritical
transmission decreases active infections on the physical compartment domain. New incidence
and unmodulated reports decrease under a non-increasing subcritical intervention rate, including
the settled constant regime; allowing that rate to rise can invalidate incidence monotonicity.
The decline in unmodulated reports starts at the corresponding incidence day plus `D`.
Weekly modulation can obscure this decline. Euler positivity is a turning hypothesis, not
a consequence of positive rates. An abrupt ramp can give a transient incidence dip on a
physical trajectory despite transmission remaining above recovery throughout.

Density and variance conclusions require `C > 0`; `σ > 0` is part of `Input`. Zero scale
has no Lebesgue density. Posterior normalization requires a measurable likelihood and finite,
positive evidence. Similarity of gradual-ramp curves and limited influence of outliers are
qualitative interpretations, without a specified quantitative bound.

Source: J. Dehning, J. Zierenberg, F. P. Spitzner, M. Wibral, J. P. Neto, M. Wilczek and
V. Priesemann, "Inferring change points in the spread of COVID-19 reveals the effectiveness
of interventions", Science 369 (2020), eabb9789, Materials and Methods, Eqs. (1)–(5) and
the likelihood specification, https://doi.org/10.1126/science.abb9789. -/
def_wanted discreteTimeSIRModel : Model

end WantedExt.Biology.DiscreteTimeSIRChangePointsWanted
