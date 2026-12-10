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

/-- Parameters of the model, with time in days: `n + 1` spreading rates `rates 0, …, rates n`,
change-point times `times i` and ramp durations `durations i` for `i < n`, the recovery rate
`recovery`, the reporting delay `delay`, the noise scale `noise`, the initial number of infected
`infected0`, the weekly amplitude `weekend` and the weekly phase `phase`. -/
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

/-- `ramp c Δ t = max 0 (min 1 ((t - (c - Δ / 2)) / Δ))`: for `Δ > 0` it is `0` up to `c - Δ / 2`,
rises linearly to `1` at `c + Δ / 2` and stays `1`; with `x / 0 = 0` it is `0` everywhere when
`Δ = 0`. -/
noncomputable def ramp (center duration t : ℝ) : ℝ :=
  max 0 (min 1 ((t - (center - duration / 2)) / duration))

/-- The joined spreading rate
`rates 0 + ∑_{i < n} (rates (i + 1) - rates i) * ramp (times i) (durations i) t`: for
`durations i > 0`, each change moves the rate from `rates i` to `rates (i + 1)` over a window of
length `durations i` centred at `times i`, and changes whose windows overlap are added. -/
noncomputable def transmission (n : ℕ) (p : Params n) (t : ℝ) : ℝ :=
  p.rates 0 + ∑ i, (p.rates i.succ - p.rates i.castSucc) *
    ramp (p.times i) (p.durations i) t

/-- An input: a number `n` of change points, parameters `Params n`, a population `N > 0` and initial
counts `S₀, I₀, R₀ ≥ 0` with `S₀ + I₀ + R₀ = N` (`I₀` is `params.infected0`), positive rates,
strictly increasing change-point times, positive durations, a joined rate
`transmission n params t > 0` for every `t`, recovery rate `μ > 0`, delay `D ≥ 0`, noise `σ > 0` and
weekly amplitude in `[0, 1]`. -/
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

/-- The weekly reporting multiplier `1 - f(t)`, where
`f(t) = (1 - f_w) (1 - |sin (π t / 7 - Φ_w / 2)|)` with `f_w` the input's weekly amplitude and `Φ_w`
its weekly phase. -/
noncomputable def weekly (a : Input) (t : ℝ) : ℝ :=
  1 - (1 - a.params.weekend) *
    (1 - |sin (π / 7 * t - a.params.phase / 2)|)

/-- Linear interpolation of a sequence `daily` recorded on days `k + 1`: `daily 0` for `t ≤ 1`, and
otherwise `(1 - w) daily k + w daily (k + 1)` with `k = ⌊t - 1⌋` and `w = t - 1 - k`. Before day
`1`, the first value is held constant; no independent prehistory is supplied. -/
noncomputable def dailyAt (daily : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then daily 0 else
    let k := Nat.floor (t - 1)
    let weight := t - 1 - (k : ℝ)
    (1 - weight) * daily k + weight * daily (k + 1)

/-- The `i`-th observation day `start + i + 1`, as a real number; observations start on day
`start + 1`. -/
def observationDay (start i : ℕ) : ℝ :=
  (start + i + 1 : ℕ)

/-- The law of `mean + scale * Z` for `Z` with Student's `t` law with four degrees of freedom
(`studentTMeasure 4`, density `(3/8) (1 + z² / 4)^(-5/2)`): the image of that law under
`z ↦ mean + scale * z`. -/
noncomputable def studentTReportLaw (mean scale : ℝ) : Measure ℝ :=
  (studentTMeasure 4).map (fun z => mean + scale * z)

/-- The Student-`t₄` report density with location `mean` and scale `s = noise * √mean`,
`3 / (8 s) * (1 + ((observation - mean) / s)² / 4)^(-5/2)`, when `mean > 0` and `noise > 0`, and `0`
otherwise. -/
noncomputable def reportLikelihood (mean noise observation : ℝ) : ℝ≥0∞ :=
  if 0 < mean ∧ 0 < noise then
    ENNReal.ofReal (3 / (8 * (noise * sqrt mean)) *
      (1 + ((observation - mean) / (noise * sqrt mean)) ^ 2 / 4) ^ (-(5 : ℝ) / 2))
  else 0

/-- The product likelihood of `m` observations `observed i` on the days `start + i + 1`, `i < m`:
the product over `i` of `reportLikelihood (reports a (start + i + 1)) σ (observed i)`, with `σ` the
input's noise. -/
noncomputable def windowLikelihood (reports : Input → ℝ → ℝ) (a : Input)
    (start m : ℕ) (observed : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin m, reportLikelihood (reports a (observationDay start i.val))
    a.params.noise (observed i)

/-- The model's objects and laws, with time in days. Counts `S_k`, `I_k`, `R_k` start from the
input's initial counts; the incidence `incidence a k = λ(k) S_k I_k / N` is the new incidence on day
`k + 1`, with the joined rate `λ` read at day `k`; the removals are `μ I_k`; the Euler updates are
`S_{k+1} = S_k - incidence a k`, `R_{k+1} = R_k + μ I_k`, `I_{k+1} = I_k + incidence a k - μ I_k`;
and `S_k + I_k + R_k = N`. Base functions solve the SIR system with rate `rates 0`, recovery rate
`μ` and population `N` (`SIR.IsSolution`) from the same counts. The unmodulated reports are
`dailyAt (incidence a) (t - D)` and the reports are `weekly a t` times them. The report, observation
and posterior fields and the five property fields (linearised growth, delay locality, the two
turning fields and the transient dip) hold under the hypotheses stated in the docstring of
`discreteTimeSIRModel`. The observations, the posterior and the base functions for `t < 0` are not
constrained outside those hypotheses. -/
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

The continuous constant-rate base reuses `SIR.IsSolution`: for every input, functions solving the
SIR system with rate `rates 0`, recovery rate `μ` and population `N` on `t ≥ 0`, starting from the
input's counts. With no change point, every `f` with `f 0 = I₀` and `f' t = (rates 0 - μ) f t` for
`t ≥ 0` equals `I₀ exp ((rates 0 - μ) t)` for `t ≥ 0`, and when `I₀ > 0` its derivative at such `t`
is positive exactly when `μ < rates 0` and negative exactly when `rates 0 < μ`. Delay locality: for
two inputs with equal population, initial counts, recovery rate and delay `D` whose joined rates
agree on every day `k < cutoff`, the unmodulated reports agree at every `t` with
`D < t < cutoff + D`, and so do the reports when the weekly amplitudes and phases also agree. If
from day `cutoff` on the joined rate is below `μ` and `0 ≤ S_k ≤ N`, `0 < I_k`, then `I_{k+1} < I_k`
for every `k ≥ cutoff`. If from day `cutoff` on the joined rate is below `μ` and non-increasing, and
`0 < S_k`, `0 < I_k`, `0 ≤ R_k`, then the incidence decreases strictly from day `cutoff` on and the
unmodulated reports decrease strictly on `[cutoff + 1 + D, ∞)`. Some input with one change point,
joined rate above `μ` at all times, and a ramp of duration below `1` that is `0` on some day `k` and
`1` on day `k + 1` has `0 < S_j`, `0 < I_j`, `0 ≤ R_j` for `j ≤ k + 3` and `incidence a (k + 1)`
below both `incidence a k` and `incidence a (k + 2)`.

At every time `t > D` with positive modelled report `C`, the report law (location `C`, scale `σ √C`)
has density `reportLikelihood C σ` and variance `2 σ² C`. For a window whose first day `start + 1`
exceeds `D`, with positive modelled reports on its days, the observations have the product of these
laws, their coordinates are independent, and their joint law has density `windowLikelihood`. For a
probability prior under which almost every parameter satisfies these window conditions, with a
measurable likelihood and evidence in `(0, ∞)`, the posterior is the prior with density likelihood
divided by evidence.

Source: J. Dehning, J. Zierenberg, F. P. Spitzner, M. Wibral, J. P. Neto, M. Wilczek and V.
Priesemann, "Inferring change points in the spread of COVID-19 reveals the effectiveness of
interventions", Science 369 (2020), eabb9789, Materials and Methods, Eqs. (1)–(5) and the likelihood
specification, and, for the transient dip, the caption of Fig. 2C and the section "Magnitude and
timing of interventions matter for the mitigation of the outbreak",
https://doi.org/10.1126/science.abb9789. The source does not prove the left-endpoint, interpolation
and superposition conventions, delay locality, the turning statements in the form given here, or the
variance `2 σ² C`; it states that the variance is proportional to the mean. -/
def_wanted discreteTimeSIRModel : Model

end WantedExt.Biology.DiscreteTimeSIRChangePointsWanted
