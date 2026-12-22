/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Hawkes process with a time-varying reproduction number

Infections (or cases) are the events `t₁ < t₂ < ⋯` of a self-exciting branching point process.
Its parameters (`Parameters`) are the rate `μ ≥ 0` of exogenous cases, the dynamic reproduction
number `R(t) ≥ 0` and a probability density `w` on `(0, ∞)` (a gamma or Weibull density in the
source) for the time between an infection and the infections it causes. Given the events before
`t`, the conditional intensity of the process is (`Parameters.intensity`, Eq. (1) of the source)

  `λ(t) = μ + ∑_{tᵢ < t} R(tᵢ) w(t - tᵢ)`.

## The process on a window

A conditional intensity defines a point process through the densities of its successive
interevent times (Rasmussen, Propositions 2.1 and 2.2). The process is observed on a window
`[0, T)`, with no event before `0`. A configuration of `n` events in the window is a strictly
increasing `τ : Fin n → ℝ` with values in `[0, T)` (`IsConfiguration`). The joint density of the
events of the process in `[0, T)`, its likelihood (Rasmussen, Proposition 3.1), is

  `jₙ(τ) = λ(τ₀) λ(τ₁) ⋯ λ(τₙ₋₁) exp(-∫₀ᵀ λ(u) du)`

with respect to Lebesgue measure on configurations: `jₙ(τ) dτ` is the probability that exactly
`n` events occur in `[0, T)`, at times in `dτ` (`Parameters.windowDensity`, with the compensator
`∫₀ᵀ λ(u) du` of `Parameters.compensator`, finite by `Parameters.compensator_lt_top`).
`Parameters.windowLaw T`, the measure on `Σ n, Fin n → ℝ` with these densities, is the law of the
events in the window (of total mass `1` when the process has finitely many events in `[0, T)`
almost surely, which is not stated here).

## The branching description

Equivalently, exogenous events form a Poisson process of rate `μ`, and each event at `tⱼ`
independently has a Poisson number of direct offspring with mean `R(tⱼ)`, at times `tⱼ` plus
independent draws from `w`. A genealogy (`Genealogy n`) records the cause of each event of a
configuration: none (an exogenous event) or an earlier event. In the window, the exogenous events
form a Poisson process of intensity `μ` on `[0, T)`, and the offspring of the event at `tⱼ` a
Poisson process of intensity `R(tⱼ) w(t - tⱼ)` on `(tⱼ, T)`, all independent given their causes
(a Poisson number of points at independent positions of a common law is a Poisson process, and so
is its restriction to an interval: Last and Penrose, Proposition 3.5 and Theorem 5.2). A Poisson
process of intensity `ν` on an interval `I` has the joint density `∏ᵢ ν(tᵢ) exp(-∫_I ν)` (its
conditional intensity is `ν`, Rasmussen, Example 2.2 and Proposition 3.1), so a
configuration with a genealogy has the product of these joint densities
(`Parameters.branchingDensity`), and `Parameters.branchingLaw T` is the measure with these
densities on configurations with genealogies.

The wanted module `WantedExt.Biology.Epidemiology.HawkesTimeVaryingReproductionWanted` states that
forgetting the genealogy turns `branchingLaw T` into `windowLaw T`, and that given the event
times, event `i` was caused by event `j < i` with probability `pᵢⱼ` and is exogenous with
probability `pᵢᵢ`.

## Main definitions

* `Parameters.intensity p τ t`: the conditional intensity `λ(t)` (Eq. (1)) given the events `τ`.
* `Parameters.windowDensity p T τ`, `Parameters.windowLaw p T`: the joint densities and the law
  of the events of the process in `[0, T)`.
* `Genealogy n`, `Parameters.branchingDensity p T τ g`, `Parameters.branchingLaw p T`: the
  branching description on `[0, T)`.
* `Parameters.triggerProb p τ i j`: `pᵢⱼ = R(tⱼ) w(tᵢ - tⱼ) / λ(tᵢ)` for `j < i` (Eq. (2)), and
  `Parameters.backgroundProb p τ i`: `pᵢᵢ = μ / λ(tᵢ)`.
* `Discretization B`, `histogram D r`: the histogram `R(t) = ∑ₖ rₖ 1{t ∈ Iₖ}` over consecutive
  intervals `Iₖ` (Eq. (3)).
* `Parameters.emUpdate p D τ k`: the expectation–maximization update
  `rₖ = ∑_{tᵢ > tⱼ} pᵢⱼ 1{tⱼ ∈ Iₖ} / Nₖ` (Eq. (4)), `Nₖ` being the number of events in `Iₖ`.

## Main results

* `Parameters.backgroundProb_add_sum_triggerProb`: for increasing event times,
  `pᵢᵢ + ∑_{j < i} pᵢⱼ = 1` when `λ(tᵢ) ≠ 0`.
* `Parameters.lintegral_offspringIntensity`: since `∫₀^∞ w = 1`, an event at `s` has direct
  offspring of total intensity `∫_s^∞ R(s) w(t - s) dt = R(s)`, its expected number of direct
  offspring; `Parameters.offspringMass_eq`, `Parameters.offspringMass_le`: `R(s) ∫_{(0, T - s)} w`
  of them, at most `R(s)`, are expected in the window.
* `Parameters.compensator_eq`: `∫₀ᵀ λ(u) du = μ |[0, T)| + ∑ⱼ ∫_{τ j}^T R(τ j) w(u - τ j) du`, the
  mean numbers of the exogenous events and of each event's direct offspring in the window, which
  are the exponents of `branchingDensity`; `Parameters.compensator_lt_top`: it is finite.
* `Parameters.emUpdate_eq`: `rₖ` is the average, over the events in `Iₖ`, of their expected
  numbers of offspring `∑ᵢ pᵢⱼ`.

The source's estimates of `R(t)` from mortality data, and its remark that early in an outbreak,
with constant `R` and few depleted susceptibles, the process approximates the SIR model, with
incidence growing like `I(t) = I₀ e^{α t}` and doubling time `ln 2 / α`, are context and are not
stated.

## References

* A. L. Bertozzi, E. Franco, G. Mohler, M. B. Short and D. Sledge, *The challenges of modeling and
  forecasting the spread of COVID-19*, Proc. Natl. Acad. Sci. USA 117 (2020) 16732–16738,
  https://doi.org/10.1073/pnas.2006520117, Results, sections A ("Exponential Growth") and B
  ("Self-Exciting Branching Process"), Eqs. (1)–(4).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2018),
  [author version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf),
  Proposition 3.5 (mixed binomial processes with Poisson mixing distribution) and Theorem 5.2
  (restriction theorem).
* J. G. Rasmussen, *Lecture notes: Temporal point processes and the conditional intensity
  function*, arXiv:1806.00221 (2018), https://doi.org/10.48550/arXiv.1806.00221, Propositions 2.1
  and 2.2 (a conditional intensity defines a point process), Example 2.2 (the conditional
  intensity of a Poisson process) and Proposition 3.1 (the likelihood on an observation interval
  `[0, T)`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction

/-- The map `Sigma.mk i` into a sigma type with its sigma-algebra is measurable. -/
private theorem measurable_sigmaMk {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (i : ι) : Measurable (Sigma.mk i : X i → Sigma X) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs i

/-- A map out of a sigma type is measurable when its restriction to every summand is. -/
private theorem measurable_of_sigmaMk {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {Y : Type*} [MeasurableSpace Y] {f : Sigma X → Y}
    (hf : ∀ i, Measurable (f ∘ Sigma.mk i)) : Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.2 fun i => hf i hs

/-- Translating a set integral over `(s, ∞)` to one over `(0, ∞)`. -/
private theorem setLIntegral_Ioi_sub (f : ℝ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ t in Ioi s, f (t - s) = ∫⁻ u in Ioi 0, f u := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have : (Ioi s).indicator (fun t => f (t - s)) = fun t => (Ioi 0).indicator f (t - s) := by
    ext t
    by_cases ht : s < t
    · simp [indicator_of_mem, ht, sub_pos.2 ht]
    · simp [indicator_of_notMem, ht, sub_pos]
  rw [this, lintegral_sub_right_eq_self (fun u => (Ioi 0).indicator f u) s]

/-- Translating a set integral over `(s, T)` to one over `(0, T - s)`. -/
private theorem setLIntegral_Ioo_sub (f : ℝ → ℝ≥0∞) (s T : ℝ) :
    ∫⁻ t in Ioo s T, f (t - s) = ∫⁻ u in Ioo 0 (T - s), f u := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have : (Ioo s T).indicator (fun t => f (t - s)) =
      fun t => (Ioo 0 (T - s)).indicator f (t - s) := by
    ext t
    by_cases ht : t ∈ Ioo s T
    · have ht' : t - s ∈ Ioo 0 (T - s) := ⟨sub_pos.2 ht.1, sub_lt_sub_right ht.2 s⟩
      simp [indicator_of_mem ht, indicator_of_mem ht']
    · have ht' : t - s ∉ Ioo 0 (T - s) := fun h => ht ⟨sub_pos.1 h.1, by linarith [h.2]⟩
      simp [indicator_of_notMem ht, indicator_of_notMem ht']
  rw [this, lintegral_sub_right_eq_self (fun u => (Ioo 0 (T - s)).indicator f u) s]

/-- **Parameters of a Hawkes process with a time-varying reproduction number:** the rate `μ ≥ 0`
of exogenous cases, the dynamic reproduction number `R(t) ≥ 0`, and a probability density `w` on
`(0, ∞)` for the time between an infection and the infections it causes. Only the values of `w`
on `(0, ∞)` enter the conditional intensity and the joint densities below, and, for increasing event
times, the triggering probabilities. -/
structure Parameters where
  /-- The rate `μ ≥ 0` of exogenous cases. -/
  μ : ℝ≥0
  /-- The dynamic reproduction number `R(t) ≥ 0`. -/
  R : ℝ → ℝ≥0
  /-- The density `w` of the time between an infection and the infections it causes. -/
  w : ℝ → ℝ≥0
  measurable_R : Measurable R
  measurable_w : Measurable w
  /-- `w` is a probability density on `(0, ∞)`. -/
  lintegral_w : ∫⁻ s in Ioi 0, (w s : ℝ≥0∞) = 1

/-- A configuration of `n` events in the window `[0, T)`: strictly increasing event times
`τ 0 < τ 1 < ⋯` in `[0, T)`. -/
def IsConfiguration (T : ℝ) {n : ℕ} (τ : Fin n → ℝ) : Prop :=
  StrictMono τ ∧ ∀ k, τ k ∈ Ico 0 T

/-- A **genealogy** of `n` ordered events: the cause of the event `k`, `none` when it is exogenous
and `some j` when the earlier event `j < k` caused it. -/
def Genealogy (n : ℕ) : Type :=
  (k : Fin n) → Option (Fin k)

instance (n : ℕ) : Fintype (Genealogy n) :=
  inferInstanceAs (Fintype ((k : Fin n) → Option (Fin k)))

instance (n : ℕ) : DecidableEq (Genealogy n) :=
  inferInstanceAs (DecidableEq ((k : Fin n) → Option (Fin k)))

/-- Genealogies form a finite set, with every subset measurable. -/
instance (n : ℕ) : MeasurableSpace (Genealogy n) :=
  ⊤

/-- The cause of the event `k`, as an event index: `none` when it is exogenous. -/
def Genealogy.cause {n : ℕ} (g : Genealogy n) (k : Fin n) : Option (Fin n) :=
  (g k).map (Fin.castLE k.isLt.le)

/-- Forgetting the genealogy of a configuration. -/
def forget : (Σ n, (Fin n → ℝ) × Genealogy n) → Σ n, Fin n → ℝ :=
  fun x => ⟨x.1, x.2.1⟩

theorem measurable_forget : Measurable forget :=
  measurable_of_sigmaMk fun n => (measurable_sigmaMk n).comp measurable_fst

namespace Parameters

variable (p : Parameters) {n : ℕ}

/-- **Conditional intensity (Eq. (1)).** Given the events `τ`, the intensity at time `t` is
`λ(t) = μ + ∑_{τ j < t} R(τ j) w(t - τ j)`: the exogenous rate plus, for each earlier event, its
reproduction number times the density of the time elapsed since it. -/
noncomputable def intensity (τ : Fin n → ℝ) (t : ℝ) : ℝ≥0 :=
  p.μ + ∑ j, if τ j < t then p.R (τ j) * p.w (t - τ j) else 0

/-- The compensator `∫₀ᵀ λ(u) du` of the intensity given the events `τ`, over `[0, T)`. -/
noncomputable def compensator (T : ℝ) (τ : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ico 0 T, (p.intensity τ u : ℝ≥0∞)

/-- **Joint density of the events in `[0, T)`.** For a configuration `τ` of `n` events in
`[0, T)`, the likelihood `λ(τ 0) ⋯ λ(τ (n - 1)) exp(-∫₀ᵀ λ(u) du)` of Rasmussen's Proposition 3.1,
`λ` being the conditional intensity given the events `τ`; `0` off configurations.
`windowDensity p T τ dτ` is the probability that exactly `n` events occur in `[0, T)`, at times in
`dτ`. -/
noncomputable def windowDensity (T : ℝ) (τ : Fin n → ℝ) : ℝ≥0∞ := by
  classical exact
    if IsConfiguration T τ then
      (∏ k, (p.intensity τ (τ k) : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (-(p.compensator T τ).toReal))
    else 0

/-- **The law of the events in `[0, T)`:** the measure on configurations `Σ n, Fin n → ℝ` whose
restriction to `n` events has the density `windowDensity p T` with respect to Lebesgue measure. -/
noncomputable def windowLaw (T : ℝ) : Measure (Σ n, Fin n → ℝ) :=
  Measure.sum fun n => (volume.withDensity (p.windowDensity T (n := n))).map (Sigma.mk n)

/-- The intensity `R(s) w(t - s)` at time `t` of the direct offspring of an event at `s`. -/
noncomputable def offspringIntensity (s t : ℝ) : ℝ≥0 :=
  p.R s * p.w (t - s)

/-- The mean number `∫_s^T R(s) w(u - s) du` of the direct offspring in `(s, T)` of an event at
`s`. -/
noncomputable def offspringMass (T s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo s T, (p.offspringIntensity s u : ℝ≥0∞)

/-- **Joint density of the branching description on `[0, T)`.** For a configuration `τ` of `n`
events in `[0, T)` with the genealogy `g`, the product of the joint densities of the Poisson
process of the exogenous events, of intensity `μ` on `[0, T)`, which is
`exp(-μ |[0, T)|) μ ^ #{k exogenous}`, and, for each event `j`, of the Poisson process of its direct
offspring in the window, of intensity `R(τ j) w(t - τ j)` on `(τ j, T)`, which is
`exp(-∫_{τ j}^T R(τ j) w(u - τ j) du) ∏_{k caused by j} R(τ j) w(τ k - τ j)`; `0` off
configurations. A Poisson number of offspring with mean `R(τ j)`, at times `τ j` plus independent
draws from `w`, form a Poisson process of intensity `R(τ j) w(t - τ j)` (Last and Penrose,
Proposition 3.5), whose offspring in `(τ j, T)` form one of the restricted intensity (their
Theorem 5.2); and a Poisson process of intensity `ν` on an interval `I` has the joint density
`∏ᵢ ν(tᵢ) exp(-∫_I ν)` (Rasmussen, Example 2.2 and Proposition 3.1). -/
noncomputable def branchingDensity (T : ℝ) (τ : Fin n → ℝ) (g : Genealogy n) : ℝ≥0∞ := by
  classical exact
    if IsConfiguration T τ then
      (ENNReal.ofReal (Real.exp (-((p.μ : ℝ≥0∞) * volume (Ico 0 T)).toReal)) *
          ∏ k with g.cause k = none, (p.μ : ℝ≥0∞)) *
        ∏ j, (ENNReal.ofReal (Real.exp (-(p.offspringMass T (τ j)).toReal)) *
          ∏ k with g.cause k = some j, (p.offspringIntensity (τ j) (τ k) : ℝ≥0∞))
    else 0

/-- **The branching description on `[0, T)`:** the measure on configurations with genealogies
`Σ n, (Fin n → ℝ) × Genealogy n` whose restriction to `n` events with the genealogy `g` has the
density `branchingDensity p T · g` with respect to Lebesgue measure. -/
noncomputable def branchingLaw (T : ℝ) : Measure (Σ n, (Fin n → ℝ) × Genealogy n) :=
  Measure.sum fun x : Σ n, Genealogy n =>
    (volume.withDensity fun τ => p.branchingDensity T τ x.2).map
      fun τ => (⟨x.1, (τ, x.2)⟩ : Σ n, (Fin n → ℝ) × Genealogy n)

/-- **Triggering probabilities (Eq. (2)).** For the events `τ`, `pᵢⱼ = R(τ j) w(τ i - τ j) / λ(τ i)`
when `j < i`, the probability that event `i` was caused by event `j`, `λ` being the conditional
intensity given the events `τ`; `0` when `i ≤ j`, and `0` when `λ(τ i) = 0` (as `x / 0 = 0`). -/
noncomputable def triggerProb (τ : Fin n → ℝ) (i j : Fin n) : ℝ≥0 :=
  if j < i then p.R (τ j) * p.w (τ i - τ j) / p.intensity τ (τ i) else 0

/-- The probability `pᵢᵢ = μ / λ(τ i)` that event `i` is exogenous; `0` when `λ(τ i) = 0` (as
`x / 0 = 0`). -/
noncomputable def backgroundProb (τ : Fin n → ℝ) (i : Fin n) : ℝ≥0 :=
  p.μ / p.intensity τ (τ i)

/-- The expected number `∑ᵢ pᵢⱼ` of direct offspring of event `j` among the events `τ` (offspring
after the last of them are not counted). -/
noncomputable def expectedOffspring (τ : Fin n → ℝ) (j : Fin n) : ℝ≥0 :=
  ∑ i, p.triggerProb τ i j

end Parameters

/-- A discretization of time into `B` consecutive intervals `Iₖ = [aₖ, aₖ₊₁)`, from the strictly
increasing breakpoints `a₀ < a₁ < ⋯ < a_B`. -/
structure Discretization (B : ℕ) where
  /-- The breakpoints `a₀ < a₁ < ⋯ < a_B`. -/
  breakpoint : Fin (B + 1) → ℝ
  strictMono_breakpoint : StrictMono breakpoint

/-- The interval `Iₖ = [aₖ, aₖ₊₁)`. -/
def Discretization.interval {B : ℕ} (D : Discretization B) (k : Fin B) : Set ℝ :=
  Ico (D.breakpoint k.castSucc) (D.breakpoint k.succ)

/-- The number `Nₖ` of the events `τ` in the interval `Iₖ`. -/
noncomputable def Discretization.eventCount {B n : ℕ} (D : Discretization B) (τ : Fin n → ℝ)
    (k : Fin B) : ℕ := by
  classical exact (Finset.univ.filter fun j => τ j ∈ D.interval k).card

/-- **Histogram reproduction number (Eq. (3)).** `R(t) = ∑ₖ rₖ 1{t ∈ Iₖ}`. -/
noncomputable def histogram {B : ℕ} (D : Discretization B) (r : Fin B → ℝ≥0) (t : ℝ) : ℝ≥0 :=
  ∑ k, (D.interval k).indicator (fun _ => r k) t

namespace Parameters

variable (p : Parameters) {n : ℕ}

/-- **Expectation–maximization update (Eq. (4)).** With the triggering probabilities `pᵢⱼ` of the
current parameters `p` and the events `τ`, the reproduction number of the interval `Iₖ` is updated
to `rₖ = ∑_{τ i > τ j} pᵢⱼ 1{τ j ∈ Iₖ} / Nₖ`, `Nₖ` being the number of events in `Iₖ` (with
`x / 0 = 0` when `Iₖ` holds no event). -/
noncomputable def emUpdate {B : ℕ} (D : Discretization B) (τ : Fin n → ℝ) (k : Fin B) : ℝ≥0 := by
  classical exact
    (∑ i, ∑ j, if τ j < τ i ∧ τ j ∈ D.interval k then p.triggerProb τ i j else 0) /
      D.eventCount τ k

/-- For increasing event times `τ`, `λ(τ i) = μ + ∑_{j < i} R(τ j) w(τ i - τ j)`: the events before
`τ i` are those with a smaller index. -/
theorem intensity_apply_of_strictMono {τ : Fin n → ℝ} (hτ : StrictMono τ) (i : Fin n) :
    p.intensity τ (τ i) = p.μ + ∑ j, if j < i then p.R (τ j) * p.w (τ i - τ j) else 0 := by
  simp only [intensity, hτ.lt_iff_lt]

/-- **The probabilities of the causes of an event add up to one:** for increasing event times `τ`,
`pᵢᵢ + ∑_{j < i} pᵢⱼ = 1` whenever `λ(τ i) ≠ 0`. -/
theorem backgroundProb_add_sum_triggerProb {τ : Fin n → ℝ} (hτ : StrictMono τ) (i : Fin n)
    (hi : p.intensity τ (τ i) ≠ 0) :
    p.backgroundProb τ i + ∑ j, p.triggerProb τ i j = 1 := by
  have hsum : ∑ j, p.triggerProb τ i j =
      (∑ j, if j < i then p.R (τ j) * p.w (τ i - τ j) else 0) / p.intensity τ (τ i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold triggerProb
    split_ifs <;> simp
  rw [backgroundProb, hsum, ← add_div, ← intensity_apply_of_strictMono p hτ, div_self hi]

/-- **Expected number of direct offspring.** Since `w` is a probability density on `(0, ∞)`, the
direct offspring of an event at `s` have total intensity `∫_s^∞ R(s) w(t - s) dt = R(s)`: in the
branching description, `R(s)` is the mean of the Poisson number of direct offspring of an event at
`s`, so `R` is a reproduction number in the branching-process sense, and an event at a time where
`R < 1` has on average fewer than one direct offspring. -/
theorem lintegral_offspringIntensity (s : ℝ) :
    ∫⁻ t in Ioi s, (p.offspringIntensity s t : ℝ≥0∞) = p.R s := by
  simp_rw [offspringIntensity, ENNReal.coe_mul]
  rw [lintegral_const_mul (f := fun t => (p.w (t - s) : ℝ≥0∞)) _
      (by exact (p.measurable_w.comp (measurable_sub_const s)).coe_nnreal_ennreal),
    setLIntegral_Ioi_sub (fun u => (p.w u : ℝ≥0∞)) s, p.lintegral_w, mul_one]

/-- The mean number of direct offspring of an event at `s` in `(s, T)` is at most `R(s)`, hence
finite. -/
theorem offspringMass_le (T s : ℝ) : p.offspringMass T s ≤ p.R s := by
  rw [← p.lintegral_offspringIntensity s]
  exact lintegral_mono_set fun u hu => hu.1

theorem offspringMass_lt_top (T s : ℝ) : p.offspringMass T s < ∞ :=
  (p.offspringMass_le T s).trans_lt ENNReal.coe_lt_top

/-- The direct offspring intensity of an event is measurable in time. -/
private theorem measurable_offspringIntensity (s : ℝ) :
    Measurable fun t => (p.offspringIntensity s t : ℝ≥0∞) :=
  (measurable_const.mul (p.measurable_w.comp (measurable_sub_const s))).coe_nnreal_ennreal

/-- **The mean number of direct offspring in the window.** An event at `s` has on average
`∫_s^T R(s) w(u - s) du = R(s) ∫_{(0, T - s)} w` direct offspring in `(s, T)`: `R(s)` times the
probability that the delay of an offspring is less than `T - s`. -/
theorem offspringMass_eq (T s : ℝ) :
    p.offspringMass T s = p.R s * ∫⁻ u in Ioo 0 (T - s), (p.w u : ℝ≥0∞) := by
  simp_rw [offspringMass, offspringIntensity, ENNReal.coe_mul]
  rw [lintegral_const_mul (f := fun t => (p.w (t - s) : ℝ≥0∞)) _
      (by exact (p.measurable_w.comp (measurable_sub_const s)).coe_nnreal_ennreal),
    setLIntegral_Ioo_sub (fun u => (p.w u : ℝ≥0∞)) s T]

/-- **The compensator splits by causes.** For event times `τ j ≥ 0`, the compensator is the mean
number `μ |[0, T)|` of exogenous events in the window plus the mean numbers
`∫_{τ j}^T R(τ j) w(u - τ j) du` of the direct offspring in `(τ j, T)` of the events:
`∫₀ᵀ λ(u) du = μ |[0, T)| + ∑ⱼ ∫_{τ j}^T R(τ j) w(u - τ j) du`. -/
theorem compensator_eq (T : ℝ) {τ : Fin n → ℝ} (h0 : ∀ j, 0 ≤ τ j) :
    p.compensator T τ = (p.μ : ℝ≥0∞) * volume (Ico 0 T) + ∑ j, p.offspringMass T (τ j) := by
  have hpt : ∀ u, (p.intensity τ u : ℝ≥0∞) = (p.μ : ℝ≥0∞) +
      ∑ j, (Ioi (τ j)).indicator (fun t => (p.offspringIntensity (τ j) t : ℝ≥0∞)) u := by
    intro u
    simp only [intensity, offspringIntensity]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : τ j < u
    · simp [hj]
    · simp [hj]
  rw [compensator]
  simp_rw [hpt]
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_finsetSum _ fun j _ =>
      (p.measurable_offspringIntensity (τ j)).indicator measurableSet_Ioi]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setLIntegral_indicator measurableSet_Ioi, offspringMass]
  congr 2
  ext u
  simp only [mem_inter_iff, mem_Ico, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨hj, _, hu⟩
    exact ⟨hj, hu⟩
  · rintro ⟨hj, hu⟩
    exact ⟨hj, (h0 j).trans hj.le, hu⟩

/-- The compensator `∫₀ᵀ λ(u) du` is finite. -/
theorem compensator_lt_top (T : ℝ) (τ : Fin n → ℝ) : p.compensator T τ < ∞ := by
  set g : Fin n → ℝ → ℝ≥0∞ := fun j =>
    (Ioi (τ j)).indicator fun t => (p.offspringIntensity (τ j) t : ℝ≥0∞) with hg
  have hgm : ∀ j, Measurable (g j) := fun j =>
    (p.measurable_offspringIntensity (τ j)).indicator measurableSet_Ioi
  have hle : ∀ u, (p.intensity τ u : ℝ≥0∞) ≤ (p.μ : ℝ≥0∞) + ∑ j, g j u := by
    intro u
    simp only [intensity]
    push_cast
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : τ j < u
    · simp [hg, hj, offspringIntensity]
    · simp [hj]
  have hind : Measurable fun u => (p.μ : ℝ≥0∞) * (Ico 0 T).indicator 1 u :=
    (measurable_one.indicator measurableSet_Ico).const_mul _
  calc p.compensator T τ
      ≤ ∫⁻ u in Ico 0 T, ((p.μ : ℝ≥0∞) + ∑ j, g j u) := lintegral_mono hle
    _ ≤ ∫⁻ u, ((p.μ : ℝ≥0∞) * (Ico 0 T).indicator 1 u + ∑ j, g j u) := by
        rw [← lintegral_indicator measurableSet_Ico]
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Ico 0 T
        · simp [indicator_of_mem hu]
        · simp [indicator_of_notMem hu]
    _ = (p.μ : ℝ≥0∞) * volume (Ico 0 T) + ∑ j, (p.R (τ j) : ℝ≥0∞) := by
        rw [lintegral_add_left hind,
          lintegral_const_mul _ (measurable_one.indicator measurableSet_Ico),
          lintegral_indicator_one measurableSet_Ico,
          lintegral_finsetSum _ fun j _ => hgm j]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hg, lintegral_indicator measurableSet_Ioi, p.lintegral_offspringIntensity]
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ?_, ?_⟩
        · rw [Real.volume_Ico]
          exact ENNReal.ofReal_lt_top
        · exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.coe_lt_top

open Classical in
/-- **The EM update is an average of expected offspring numbers.** For increasing event times,
`rₖ = (∑_{τ j ∈ Iₖ} ∑ᵢ pᵢⱼ) / Nₖ`: the average expected number of offspring of the events in
`Iₖ`. -/
theorem emUpdate_eq {B : ℕ} (D : Discretization B) {τ : Fin n → ℝ} (hτ : StrictMono τ)
    (k : Fin B) : p.emUpdate D τ k =
      (∑ j with τ j ∈ D.interval k, p.expectedOffspring τ j) / D.eventCount τ k := by
  classical
  unfold emUpdate expectedOffspring
  congr 1
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : τ j ∈ D.interval k
  · simp only [hj, and_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hji : j < i
    · simp [hτ hji]
    · simp [triggerProb, hji, hτ.lt_iff_lt]
  · simp [hj]

end Parameters

end Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction
