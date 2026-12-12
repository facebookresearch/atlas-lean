/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval predictor for a discrete-time SEIR model with time-varying parameters

A daily SEIR model with deaths on a population of size `N = S + E + I + R + D`:

* `S (t + 1) = S t - b (p (t - τp) I t + r (t - τr) E t) / N * S t`,
* `E (t + 1) = (1 - (1 + κ) σ) E t + b (p (t - τp) I t + r (t - τr) E t) / N * S t`,
* `I (t + 1) = (1 - γ - μ) I t + σ E t`,
* `R (t + 1) = R t + γ I t + κ σ E t`,
* `D (t + 1) = D t + μ I t`.

Here `b` is the transmission rate, `p t` and `r t` are the daily contact numbers of infectious and
exposed individuals, acting with delays `τp` and `τr`, `σ` and `κ σ` are the rates at which the
exposed become infectious or recover without symptoms, and `γ` and `μ` are the recovery and death
rates. The rates `b`, `σ`, `γ`, `μ` may change from day to day. Delays use natural subtraction:
for `t < τp` the contact number `p (t - τp)` is `p 0`, as in the source, and likewise for `r`.

The interval predictor `predictor` propagates lower and upper bounds of all five compartments
from interval bounds on the rates, the contact numbers and the initial state. Its upper
exposed, infectious, recovered and dead compartments are capped at `N`.

## Main definitions

* `State`: the five compartments.
* `Rates`: the rates `b`, `σ`, `γ`, `μ` of one day.
* `step`: one day of the model.
* `lowerStep`, `upperStep`: one day of the lower and upper predictor.
* `predictor`: the pair of lower and upper predicted states on day `t`.

## Main results

* `step_total`: the model conserves the population.
* `predictor_encloses`: under the source's conditions (10) and the ordering `pHi t ≤ rHi t` of the
  upper contact bounds, every compartment lies within its predicted interval on every day, and
  every predicted bound lies in `[0, N]`.

## References

* D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on a
  SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 2 (model (1a)–(1e))
  and Section 5.2 (Eqs. (7)–(10), Theorem 1 with proof),
  <https://doi.org/10.1016/j.arcontrol.2021.01.006>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SEIRIntervalPredictor

/-- The compartments of the SEIR model with deaths: susceptible `S`, exposed `E`, infectious `I`,
recovered `R` and dead `D`, as real numbers.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 2, model (1),
<https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
structure State where
  /-- Susceptible individuals. -/
  S : ℝ
  /-- Exposed individuals. -/
  E : ℝ
  /-- Infectious individuals. -/
  I : ℝ
  /-- Recovered individuals. -/
  R : ℝ
  /-- Dead individuals. -/
  D : ℝ

namespace State

/-- The componentwise order on states. -/
instance : LE State where
  le x y := x.S ≤ y.S ∧ x.E ≤ y.E ∧ x.I ≤ y.I ∧ x.R ≤ y.R ∧ x.D ≤ y.D

theorem le_def {x y : State} :
    x ≤ y ↔ x.S ≤ y.S ∧ x.E ≤ y.E ∧ x.I ≤ y.I ∧ x.R ≤ y.R ∧ x.D ≤ y.D :=
  Iff.rfl

/-- The state with every compartment equal to `c`. -/
def const (c : ℝ) : State := ⟨c, c, c, c, c⟩

/-- The total population `S + E + I + R + D`. -/
def total (x : State) : ℝ := x.S + x.E + x.I + x.R + x.D

end State

/-- The rates of one day of the SEIR model with deaths: the transmission rate `b`, the rate `σ` at
which the exposed become infectious, the recovery rate `γ` and the death rate `μ`.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 2, model (1),
<https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
structure Rates where
  /-- Transmission rate. -/
  b : ℝ
  /-- Rate at which the exposed become infectious. -/
  σ : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Death rate. -/
  μ : ℝ

namespace Rates

/-- The componentwise order on rates. -/
instance : LE Rates where
  le ρ ρ' := ρ.b ≤ ρ'.b ∧ ρ.σ ≤ ρ'.σ ∧ ρ.γ ≤ ρ'.γ ∧ ρ.μ ≤ ρ'.μ

theorem le_def {ρ ρ' : Rates} :
    ρ ≤ ρ' ↔ ρ.b ≤ ρ'.b ∧ ρ.σ ≤ ρ'.σ ∧ ρ.γ ≤ ρ'.γ ∧ ρ.μ ≤ ρ'.μ :=
  Iff.rfl

end Rates

/-- **One day of the SEIR model with deaths.** For a population size `N`, a ratio `κ`, the rates
`ρ = (b, σ, γ, μ)` of the day and the delayed contact numbers `p` of the infectious and `r` of the
exposed, the state `(S, E, I, R, D)` moves to

* `S - b (p I + r E) / N * S`,
* `(1 - (1 + κ) σ) E + b (p I + r E) / N * S`,
* `(1 - γ - μ) I + σ E`,
* `R + γ I + κ σ E`,
* `D + μ I`.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 2, model (1a)–(1e), with the
rate `σ' = κ σ` of Section 2.2.1, <https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
noncomputable def step (N κ : ℝ) (ρ : Rates) (p r : ℝ) (x : State) : State where
  S := x.S - ρ.b * (p * x.I + r * x.E) / N * x.S
  E := (1 - (1 + κ) * ρ.σ) * x.E + ρ.b * (p * x.I + r * x.E) / N * x.S
  I := (1 - ρ.γ - ρ.μ) * x.I + ρ.σ * x.E
  R := x.R + ρ.γ * x.I + κ * ρ.σ * x.E
  D := x.D + ρ.μ * x.I

/-- **One day of the lower interval predictor.** From the lower and upper predicted states `lo`
and `hi`, the lower and upper rate bounds `ρLo = (b̲, σ̲, γ̲, μ̲)` and `ρHi = (b̄, σ̄, γ̄, μ̄)`, and
the lower and upper bounds `pLo`, `pHi` and `rLo`, `rHi` of the delayed contact numbers of the
infectious and of the exposed, the lower prediction moves to

* `S = (1 - b̄ (pHi * hi.I + rHi * hi.E) / N) * lo.S`,
* `E = (1 - (1 + κ) σ̄ + b̲ rLo / N * lo.S) * lo.E + pLo b̲ (lo.I * lo.S) / N`,
* `I = (1 - γ̄ - μ̄) lo.I + σ̲ lo.E`,
* `R = lo.R + γ̲ lo.I + κ σ̲ lo.E`,
* `D = lo.D + μ̲ lo.I`.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.2, Eq. (9),
<https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
noncomputable def lowerStep (N κ : ℝ) (ρLo ρHi : Rates) (pLo pHi rLo rHi : ℝ)
    (lo hi : State) : State where
  S := (1 - ρHi.b * (pHi * hi.I + rHi * hi.E) / N) * lo.S
  E := (1 - (1 + κ) * ρHi.σ + ρLo.b * rLo / N * lo.S) * lo.E + pLo * ρLo.b * (lo.I * lo.S) / N
  I := (1 - ρHi.γ - ρHi.μ) * lo.I + ρLo.σ * lo.E
  R := lo.R + ρLo.γ * lo.I + κ * ρLo.σ * lo.E
  D := lo.D + ρLo.μ * lo.I

/-- **One day of the upper interval predictor.** With the notation of `lowerStep`, the upper
prediction moves to

* `S = (1 - b̲ (pLo * lo.I + rLo * lo.E) / N) * hi.S`,
* `E = min N ((1 - (1 + κ) σ̲ + b̄ rHi / N * hi.S) * hi.E + pHi b̄ (hi.I * hi.S) / N)`,
* `I = min N ((1 - γ̲ - μ̲) hi.I + σ̄ hi.E)`,
* `R = min N (hi.R + γ̄ hi.I + κ σ̄ hi.E)`,
* `D = min N (hi.D + μ̄ hi.I)`,

the lower predictor with all lower and upper bounds exchanged and the exposed, infectious,
recovered and dead compartments capped at `N`.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.2, Eq. (9),
<https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
noncomputable def upperStep (N κ : ℝ) (ρLo ρHi : Rates) (pLo pHi rLo rHi : ℝ)
    (lo hi : State) : State where
  S := (1 - ρLo.b * (pLo * lo.I + rLo * lo.E) / N) * hi.S
  E := min N
    ((1 - (1 + κ) * ρLo.σ + ρHi.b * rHi / N * hi.S) * hi.E + pHi * ρHi.b * (hi.I * hi.S) / N)
  I := min N ((1 - ρLo.γ - ρLo.μ) * hi.I + ρHi.σ * hi.E)
  R := min N (hi.R + ρHi.γ * hi.I + κ * ρHi.σ * hi.E)
  D := min N (hi.D + ρHi.μ * hi.I)

/-- **The interval predictor.** The pair of lower and upper predicted states on day `t`: on day `0`
the initial bounds `(lo₀, hi₀)`, and on day `t + 1` the result of `lowerStep` and `upperStep`
applied to the pair of day `t`, with the constant rate bounds `ρLo`, `ρHi` and the contact-number
bounds `pLo (t - τp)`, `pHi (t - τp)`, `rLo (t - τr)`, `rHi (t - τr)` read with the delays `τp` and
`τr`. The subtraction is that of natural numbers, so for `t < τp` the bounds of day `0` are read,
as the source reads `p 0` before the delay has elapsed.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 5.2, Eq. (9), and Section 2
for the delays, <https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
noncomputable def predictor (N κ : ℝ) (τp τr : ℕ) (ρLo ρHi : Rates) (pLo pHi rLo rHi : ℕ → ℝ)
    (lo₀ hi₀ : State) : ℕ → State × State
  | 0 => (lo₀, hi₀)
  | t + 1 =>
    let q := predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t
    (lowerStep N κ ρLo ρHi (pLo (t - τp)) (pHi (t - τp)) (rLo (t - τr)) (rHi (t - τr)) q.1 q.2,
      upperStep N κ ρLo ρHi (pLo (t - τp)) (pHi (t - τp)) (rLo (t - τr)) (rHi (t - τr)) q.1 q.2)

/-- **The SEIR model conserves the population.** One day of the model (`step`) leaves
`S + E + I + R + D` unchanged.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 2 (the total population
`N = S + E + I + R + D`), <https://doi.org/10.1016/j.arcontrol.2021.01.006>; the computation is
derived here. -/
theorem step_total (N κ : ℝ) (ρ : Rates) (p r : ℝ) (x : State) :
    (step N κ ρ p r x).total = x.total := by
  simp only [step, State.total]
  ring

/-- The bounds of one day, used in the induction of `predictor_encloses`. -/
private theorem step_mem {N κ p r pLo pHi rLo rHi : ℝ} {ρ ρLo ρHi : Rates} {x lo hi : State}
    (hN : 0 < N) (hκ : 0 ≤ κ) (hρ : ρLo ≤ ρ ∧ ρ ≤ ρHi)
    (hρLo : 0 ≤ ρLo.b ∧ 0 ≤ ρLo.σ ∧ 0 ≤ ρLo.γ ∧ 0 ≤ ρLo.μ)
    (hp : pLo ≤ p ∧ p ≤ pHi) (hr : rLo ≤ r ∧ r ≤ rHi) (hpLo : 0 ≤ pLo) (hrLo : 0 ≤ rLo)
    (hbp : 2 * ρHi.b * pHi ≤ 1) (hbr : 2 * ρHi.b * rHi ≤ 1) (hσ : ρHi.σ ≤ 1 / (1 + κ))
    (hγμ : ρHi.γ + ρHi.μ ≤ 1)
    (hlo : State.const 0 ≤ lo) (hlox : lo ≤ x) (hxhi : x ≤ hi) (hhi : hi ≤ State.const N)
    (htot : x.total = N) :
    State.const 0 ≤ lowerStep N κ ρLo ρHi pLo pHi rLo rHi lo hi ∧
      lowerStep N κ ρLo ρHi pLo pHi rLo rHi lo hi ≤ step N κ ρ p r x ∧
      step N κ ρ p r x ≤ upperStep N κ ρLo ρHi pLo pHi rLo rHi lo hi ∧
      upperStep N κ ρLo ρHi pLo pHi rLo rHi lo hi ≤ State.const N ∧
      (step N κ ρ p r x).total = N := by
  have htot' : (step N κ ρ p r x).total = N := by rw [step_total]; exact htot
  obtain ⟨⟨hbL, hσL, hγL, hμL⟩, ⟨hbH, hσH, hγH, hμH⟩⟩ := hρ
  obtain ⟨hb₀, hσ₀, hγ₀, hμ₀⟩ := hρLo
  obtain ⟨hlS, hlE, hlI, hlR, hlD⟩ := hlo
  obtain ⟨hxS, hxE, hxI, hxR, hxD⟩ := hlox
  obtain ⟨hhS, hhE, hhI, hhR, hhD⟩ := hxhi
  obtain ⟨hNS, hNE, hNI, hNR, hND⟩ := hhi
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hr₁, hr₂⟩ := hr
  simp only [State.const] at hlS hlE hlI hlR hlD hNS hNE hNI hNR hND
  simp only [State.le_def, State.const, State.total, lowerStep, upperStep, step] at htot' ⊢
  -- Nonnegativity of the actual rates, contacts and compartments.
  have hb : 0 ≤ ρ.b := hb₀.trans hbL
  have hσ' : 0 ≤ ρ.σ := hσ₀.trans hσL
  have hγ' : 0 ≤ ρ.γ := hγ₀.trans hγL
  have hμ' : 0 ≤ ρ.μ := hμ₀.trans hμL
  have hp0 : 0 ≤ p := hpLo.trans hp₁
  have hr0 : 0 ≤ r := hrLo.trans hr₁
  have hbH0 : 0 ≤ ρHi.b := hb.trans hbH
  have hpH0 : 0 ≤ pHi := hp0.trans hp₂
  have hrH0 : 0 ≤ rHi := hr0.trans hr₂
  have hxS0 : 0 ≤ x.S := hlS.trans hxS
  have hxE0 : 0 ≤ x.E := hlE.trans hxE
  have hxI0 : 0 ≤ x.I := hlI.trans hxI
  have hhS0 : 0 ≤ hi.S := hxS0.trans hhS
  have hhE0 : 0 ≤ hi.E := hxE0.trans hhE
  have hhI0 : 0 ≤ hi.I := hxI0.trans hhI
  have hκ1 : 0 < 1 + κ := by linarith
  -- The infection forces `Flo ≤ F ≤ Fhi ≤ 1`.
  set Fhi := ρHi.b * (pHi * hi.I + rHi * hi.E) / N with hFhi
  set F := ρ.b * (p * x.I + r * x.E) / N with hF
  set Flo := ρLo.b * (pLo * lo.I + rLo * lo.E) / N with hFlo
  have hFlo0 : 0 ≤ Flo := by positivity
  have hFloF : Flo ≤ F := by rw [hFlo, hF]; gcongr
  have hFFhi : F ≤ Fhi := by rw [hF, hFhi]; gcongr
  have hFhi1 : Fhi ≤ 1 := by
    rw [hFhi, div_le_one hN]
    have h1 : ρHi.b * pHi * hi.I ≤ 1 / 2 * hi.I :=
      mul_le_mul_of_nonneg_right (by linarith) hhI0
    have h2 : ρHi.b * rHi * hi.E ≤ 1 / 2 * hi.E :=
      mul_le_mul_of_nonneg_right (by linarith) hhE0
    have h3 : ρHi.b * (pHi * hi.I + rHi * hi.E) = ρHi.b * pHi * hi.I + ρHi.b * rHi * hi.E := by
      ring
    linarith
  -- The coefficients of the exposed compartment.
  set cLo := 1 - (1 + κ) * ρHi.σ + ρLo.b * rLo / N * lo.S with hcLo
  set cHi := 1 - (1 + κ) * ρLo.σ + ρHi.b * rHi / N * hi.S with hcHi
  set c := 1 - (1 + κ) * ρ.σ + ρ.b * r / N * x.S with hc
  have hσκ : (1 + κ) * ρHi.σ ≤ 1 := by
    rw [le_div_iff₀ hκ1] at hσ
    linarith
  have hcLo0 : 0 ≤ cLo := by
    have : 0 ≤ ρLo.b * rLo / N * lo.S := by positivity
    linarith
  have hcLoc : cLo ≤ c := by
    have h1 : (1 + κ) * ρ.σ ≤ (1 + κ) * ρHi.σ := mul_le_mul_of_nonneg_left hσH hκ1.le
    have h2 : ρLo.b * rLo / N * lo.S ≤ ρ.b * r / N * x.S := by gcongr
    linarith
  have hccHi : c ≤ cHi := by
    have h1 : (1 + κ) * ρLo.σ ≤ (1 + κ) * ρ.σ := mul_le_mul_of_nonneg_left hσL hκ1.le
    have h2 : ρ.b * r / N * x.S ≤ ρHi.b * rHi / N * hi.S := by gcongr
    linarith
  have hc0 : 0 ≤ c := hcLo0.trans hcLoc
  -- The next state of the trajectory.
  set nS := x.S - F * x.S with hnS
  set nE := (1 - (1 + κ) * ρ.σ) * x.E + F * x.S with hnE
  set nI := (1 - ρ.γ - ρ.μ) * x.I + ρ.σ * x.E with hnI
  set nR := x.R + ρ.γ * x.I + κ * ρ.σ * x.E with hnR
  set nD := x.D + ρ.μ * x.I with hnD
  have hnS' : nS = (1 - F) * x.S := by rw [hnS]; ring
  have hnE' : nE = c * x.E + p * ρ.b * (x.I * x.S) / N := by
    rw [hnE, hF, hc]
    field_simp
    ring
  -- The lower predictor is nonnegative and stays below the trajectory.
  have hlS' : 0 ≤ (1 - Fhi) * lo.S := mul_nonneg (by linarith) hlS
  have hlE' : 0 ≤ cLo * lo.E + pLo * ρLo.b * (lo.I * lo.S) / N := by positivity
  have hlI' : 0 ≤ (1 - ρHi.γ - ρHi.μ) * lo.I + ρLo.σ * lo.E := by
    have : 0 ≤ 1 - ρHi.γ - ρHi.μ := by linarith
    positivity
  have hlR' : 0 ≤ lo.R + ρLo.γ * lo.I + κ * ρLo.σ * lo.E := by positivity
  have hlD' : 0 ≤ lo.D + ρLo.μ * lo.I := by positivity
  have hS₁ : (1 - Fhi) * lo.S ≤ nS := by
    rw [hnS']
    exact mul_le_mul (by linarith) hxS hlS (by linarith)
  have hE₁ : cLo * lo.E + pLo * ρLo.b * (lo.I * lo.S) / N ≤ nE := by
    rw [hnE']
    have h1 : cLo * lo.E ≤ c * x.E := mul_le_mul hcLoc hxE hlE hc0
    have h2 : pLo * ρLo.b * (lo.I * lo.S) / N ≤ p * ρ.b * (x.I * x.S) / N := by gcongr
    linarith
  have hI₁ : (1 - ρHi.γ - ρHi.μ) * lo.I + ρLo.σ * lo.E ≤ nI := by
    have h1 : (1 - ρHi.γ - ρHi.μ) * lo.I ≤ (1 - ρ.γ - ρ.μ) * x.I :=
      mul_le_mul (by linarith) hxI hlI (by linarith)
    have h2 : ρLo.σ * lo.E ≤ ρ.σ * x.E := mul_le_mul hσL hxE hlE hσ'
    linarith
  have hR₁ : lo.R + ρLo.γ * lo.I + κ * ρLo.σ * lo.E ≤ nR := by
    have h1 : ρLo.γ * lo.I ≤ ρ.γ * x.I := mul_le_mul hγL hxI hlI hγ'
    have h2 : κ * ρLo.σ * lo.E ≤ κ * ρ.σ * x.E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hσL hκ) hxE hlE (by positivity)
    linarith
  have hD₁ : lo.D + ρLo.μ * lo.I ≤ nD := by
    have := mul_le_mul hμL hxI hlI hμ'
    linarith
  -- The trajectory stays nonnegative, hence below `N`.
  have hnS0 : 0 ≤ nS := hlS'.trans hS₁
  have hnE0 : 0 ≤ nE := hlE'.trans hE₁
  have hnI0 : 0 ≤ nI := hlI'.trans hI₁
  have hnR0 : 0 ≤ nR := hlR'.trans hR₁
  have hnD0 : 0 ≤ nD := hlD'.trans hD₁
  -- The upper predictor stays above the trajectory and below `N`.
  have hS₂ : nS ≤ (1 - Flo) * hi.S := by
    rw [hnS']
    exact mul_le_mul (by linarith) hhS hxS0 (by linarith)
  have hE₂ : nE ≤ min N (cHi * hi.E + pHi * ρHi.b * (hi.I * hi.S) / N) := by
    refine le_min (by linarith) ?_
    rw [hnE']
    have h1 : c * x.E ≤ cHi * hi.E := mul_le_mul hccHi hhE hxE0 (hc0.trans hccHi)
    have h2 : p * ρ.b * (x.I * x.S) / N ≤ pHi * ρHi.b * (hi.I * hi.S) / N := by gcongr
    linarith
  have hI₂ : nI ≤ min N ((1 - ρLo.γ - ρLo.μ) * hi.I + ρHi.σ * hi.E) := by
    refine le_min (by linarith) ?_
    have h1 : (1 - ρ.γ - ρ.μ) * x.I ≤ (1 - ρLo.γ - ρLo.μ) * hi.I :=
      mul_le_mul (by linarith) hhI hxI0 (by linarith)
    have h2 : ρ.σ * x.E ≤ ρHi.σ * hi.E := mul_le_mul hσH hhE hxE0 (hσ'.trans hσH)
    linarith
  have hR₂ : nR ≤ min N (hi.R + ρHi.γ * hi.I + κ * ρHi.σ * hi.E) := by
    refine le_min (by linarith) ?_
    have h1 : ρ.γ * x.I ≤ ρHi.γ * hi.I := mul_le_mul hγH hhI hxI0 (hγ'.trans hγH)
    have h2 : κ * ρ.σ * x.E ≤ κ * ρHi.σ * hi.E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hσH hκ) hhE hxE0
        (mul_nonneg hκ (hσ'.trans hσH))
    linarith
  have hD₂ : nD ≤ min N (hi.D + ρHi.μ * hi.I) := by
    refine le_min (by linarith) ?_
    have := mul_le_mul hμH hhI hxI0 (hμ'.trans hμH)
    linarith
  have hhS' : (1 - Flo) * hi.S ≤ N := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - Flo ≤ 1) hhS0
    linarith
  exact ⟨⟨hlS', hlE', hlI', hlR', hlD'⟩, ⟨hS₁, hE₁, hI₁, hR₁, hD₁⟩, ⟨hS₂, hE₂, hI₂, hR₂, hD₂⟩,
    ⟨hhS', min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _⟩, htot'⟩

/-- **Interval predictor for a discrete-time SEIR model with time-varying parameters.** Let `x` be
a trajectory of the SEIR model with deaths (`step`) on a population of size `N > 0`, with
`κ ≥ 0`, rates `ρ t` (transmission, onset, recovery, death) and contact numbers `p t ≤ r t`, read
with the delays `τp` and `τr` (natural subtraction: `p (t - τp) = p 0` for `t < τp`). Suppose
that:

* the initial population is `N`: `S 0 + E 0 + I 0 + R 0 + D 0 = N`;
* `ρLo ≤ ρ t ≤ ρHi` componentwise for every `t`, with `ρLo ≥ 0`;
* `pLo t ≤ p t ≤ pHi t` and `rLo t ≤ r t ≤ rHi t` for every `t`, with `pLo t ≥ 0` and
  `rLo t ≥ 0`;
* the upper contact bounds are ordered like the contact numbers: `pHi t ≤ rHi t` for every `t`;
* the initial state lies between `lo₀` and `hi₀`, and `0 ≤ lo₀ ≤ hi₀ ≤ N` componentwise;
* conditions (10): `2 * ρHi.b * rHi t ≤ 1` for every `t` (that is,
  `2 b̄ sup_t r̄_t ≤ 1`), `ρHi.σ ≤ 1 / (1 + κ)` and `ρHi.γ + ρHi.μ ≤ 1`.

Then on every day `t` the lower and upper predicted states `(predictor … t).1` and
`(predictor … t).2` satisfy `lower ≤ x t ≤ upper` componentwise, and every predicted bound lies
in `[0, N]`.

The source's proof bounds the infection force of the lower susceptible predictor using
`r_t ≥ p_t`, applied to the upper contact bounds; the ordering `pHi t ≤ rHi t` is that step's
assumption. The source's bounds (7) do not state it, but it holds for the bounds the source
builds, nominal values `± δ %` with the same `δ` for `p` and `r`, since its nominal contact
numbers satisfy `p t ≤ r t`. For arbitrary bounds it is needed: without it the conclusion fails,
and the test library gives an instance satisfying every other hypothesis whose lower susceptible
prediction is negative on day 1 and exceeds the trajectory on day 2. With it, the ordering
`p t ≤ r t` of the contact numbers themselves is not needed, so `_hpr` is unused. The rate `μ`
gets interval bounds like the other rates, which the source's (7) omits but its predictor (9)
uses.

Source: D. Efimov and R. Ushirobira, *On an interval prediction of COVID-19 development based on
a SEIR epidemic model*, Annual Reviews in Control 51 (2021), Section 2 (model (1a)–(1e)) and
Section 5.2 (Eqs. (7)–(10), Theorem 1), <https://doi.org/10.1016/j.arcontrol.2021.01.006>. -/
theorem predictor_encloses {N κ : ℝ} {τp τr : ℕ} {ρ : ℕ → Rates} {ρLo ρHi : Rates}
    {p r pLo pHi rLo rHi : ℕ → ℝ} {x : ℕ → State} {lo₀ hi₀ : State}
    (hN : 0 < N) (hκ : 0 ≤ κ)
    (hx : ∀ t, x (t + 1) = step N κ (ρ t) (p (t - τp)) (r (t - τr)) (x t))
    (htotal : (x 0).total = N)
    (hρ : ∀ t, ρLo ≤ ρ t ∧ ρ t ≤ ρHi) (hρLo : 0 ≤ ρLo.b ∧ 0 ≤ ρLo.σ ∧ 0 ≤ ρLo.γ ∧ 0 ≤ ρLo.μ)
    (hp : ∀ t, pLo t ≤ p t ∧ p t ≤ pHi t) (hr : ∀ t, rLo t ≤ r t ∧ r t ≤ rHi t)
    (hpLo : ∀ t, 0 ≤ pLo t) (hrLo : ∀ t, 0 ≤ rLo t)
    (_hpr : ∀ t, p t ≤ r t) (hprHi : ∀ t, pHi t ≤ rHi t)
    (hinit : State.const 0 ≤ lo₀ ∧ lo₀ ≤ x 0 ∧ x 0 ≤ hi₀ ∧ hi₀ ≤ State.const N)
    (hb : ∀ t, 2 * ρHi.b * rHi t ≤ 1) (hσ : ρHi.σ ≤ 1 / (1 + κ)) (hγμ : ρHi.γ + ρHi.μ ≤ 1) :
    ∀ t, (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).1 ≤ x t ∧
      x t ≤ (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).2 ∧
      State.const 0 ≤ (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).1 ∧
      (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).1 ≤ State.const N ∧
      State.const 0 ≤ (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).2 ∧
      (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).2 ≤ State.const N := by
  -- The invariant: `0 ≤ lower ≤ x ≤ upper ≤ N` and the population is `N`.
  have key : ∀ t, State.const 0 ≤ (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).1 ∧
      (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).1 ≤ x t ∧
      x t ≤ (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).2 ∧
      (predictor N κ τp τr ρLo ρHi pLo pHi rLo rHi lo₀ hi₀ t).2 ≤ State.const N ∧
      (x t).total = N := by
    intro t
    induction t with
    | zero => exact ⟨hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2, htotal⟩
    | succ t ih =>
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih
      rw [hx]
      have hbp : 2 * ρHi.b * pHi (t - τp) ≤ 1 := by
        have hbH : 0 ≤ ρHi.b := hρLo.1.trans ((hρ 0).1.1.trans (hρ 0).2.1)
        nlinarith [mul_le_mul_of_nonneg_left (hprHi (t - τp)) hbH, hb (t - τp)]
      exact step_mem hN hκ (hρ t) hρLo (hp (t - τp)) (hr (t - τr)) (hpLo (t - τp))
        (hrLo (t - τr)) hbp (hb (t - τr)) hσ hγμ h₁ h₂ h₃ h₄ h₅
  intro t
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := key t
  obtain ⟨hlS, hlE, hlI, hlR, hlD⟩ := h₁
  obtain ⟨hxS, hxE, hxI, hxR, hxD⟩ := h₂
  obtain ⟨hhS, hhE, hhI, hhR, hhD⟩ := h₃
  obtain ⟨hNS, hNE, hNI, hNR, hND⟩ := h₄
  simp only [State.const] at hlS hlE hlI hlR hlD hNS hNE hNI hNR hND
  refine ⟨⟨hxS, hxE, hxI, hxR, hxD⟩, ⟨hhS, hhE, hhI, hhR, hhD⟩, ⟨hlS, hlE, hlI, hlR, hlD⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hNS, hNE, hNI, hNR, hND⟩⟩ <;>
    simp only [State.const] <;> linarith

end Domains.Biology.Epidemiology.SEIRIntervalPredictor
