/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Generating-function PDE for a state-dependent Hawkes epidemic

In the early phase of an epidemic the susceptible pool is treated as infinite, and the cumulative
number of infections `C` is a self-exciting counting process with stochastic intensity

`Λ_t = λ^∞(I_t, R_t) + ∫₀ᵗ Q_s e^{-r(t-s)} dC_s`,  `λ^∞(i, ρ) = λ₀ + i log α + ρ log β`,

where `I_t` is the number of currently infected individuals, `R_t` the number of recovered ones,
`α > 1`, `β ≥ 1`, `λ₀, r > 0`, and the quarantine levels `Q_n` are i.i.d. with `P(Q ≤ 0) = 0`.
Each
infected individual recovers after an independent `Exp(μ)` time. The joint transform
`φ(t, z, w, s) = E[z^{I_t} w^{R_t} e^{-sΛ_t}]` then solves the first-order linear PDE

`∂_t φ + [rs - 1 + α^{-s} M_Q(s) z] ∂_s φ + [(μ + rs log α) z - μ (α/β)^s w] ∂_z φ
  + [rs log β] w ∂_w φ = -λ₀ r s φ`,

with `φ(0, z, w, s) = z^{i₀} e^{-s(λ₀ + i₀ log α)}` and `M_Q(s) = E[e^{-sQ}]`.

## The model in Lean

The infection times `T` and the recovery times `S` are strictly increasing positive sequences
tending to infinity, so `eventCount T` and `eventCount S` are counting processes with unit jumps
and no explosion. The recovered count is `R = eventCount S`, and `I = i₀ + eventCount T - R` is
the current number of infected individuals, an `ℕ`-valued process (so recoveries never exceed the
individuals ever infected). The intensity `Λ` is the baseline `λ^∞(I_t, R_t)` plus the
self-excitation `∑_{n : T_n ≤ t} Q_n e^{-r(t - T_n)}`, which is `∫₀ᵗ Q_s e^{-r(t-s)} dC_s` written
out over the infection times.

The dynamics are the two compensator hypotheses, both for one filtration `𝓕`:

* `hmark`: for every bounded measurable `g`, `∑_{n : T_n ≤ t} g(Q_n) - E[g(Q)] ∫₀ᵗ Λ` is a
  martingale. With `g = 1` this is the source's Equation (6), that the infection count has
  stochastic intensity `Λ`; for general `g` it says that the marks are i.i.d. with law `Qlaw` and
  independent of the past, the source's hypothesis on the quarantine levels `Q_n`.
* `hrec`: `R_t - μ ∫₀ᵗ I` is a martingale, which is the exponential recovery assumption (A3) in
  the form the source uses it, its Equation (10): recoveries have intensity `μ I_t`.

An infection and a recovery never fall at the same instant (`hTS`), an event of probability zero
in the source's model, where the two kinds of event are driven by independent exponential clocks.
The hypothesis is needed: the two compensators above constrain the infections and the recoveries
separately, so without it a process that lets a recovery happen exactly at an infection time
keeps both compensators while changing the generator, and the PDE fails for it. With no common
jumps the two are the compensators of the two-type marked point process and determine its law.

## Scope and conventions

* The source *assumes* that `(I, R, Λ)` is Markov, and notes that assumptions (A3) (exponential
  recovery) and (A4) (exponential kernel) achieve it; both are part of the model hypotheses here,
  so Markovianity is not stated separately as a conclusion.
* The transform is defined for all `z, w : ℂ` and `s : ℝ`, and the initial condition is stated for
  all of them. The PDE is stated on `0 < t`, `‖z‖ < 1`, `‖w‖ < 1`, `0 < s`, where all four partial
  derivatives are two-sided: on `‖z‖ = 1` or `‖w‖ = 1` the transform need not be differentiable,
  at `s = 0` and `t = 0` only one-sided derivatives exist. The conclusion asserts the existence of
  the four derivatives together with the identity they satisfy, rather than using `deriv`, whose
  junk value would make the identity vacuous where a derivative fails to exist.
* `β ≥ 1` is assumed, so the baseline `λ^∞` is never negative, as the source requires. The
  source's other case, `0 < β < 1` with the process stopped before the baseline turns negative,
  is a different process — after the stopping time its dynamics are not those of `hmark` and
  `hrec` — and is not covered here.
* The parameter positivity `0 < λ₀`, `0 < r`, `0 < μ` and the finiteness of the moment generating
  function of `Q` near `0` are the source's standing assumptions, which the identity itself does
  not need: for `s > 0`, `M_Q(s) = E[e^{-sQ}] ≤ 1` already because `Q > 0`. They are kept as the
  source states them, with a leading underscore: `_hlam0`, `_hr`, `_hmu`, `_hQmgf`. `α > 1` and
  `β ≥ 1` are used, since `α^{-s}` and `(α/β)^s` are the real powers `e^{-s log α}` and
  `e^{s (log α - log β)}` of the jumps of `Λ`.

## Sources

* Jonathan A. Chávez Casillas, "A stochastic model for the early stages of highly contagious
  epidemics by using a state-dependent point process", *Communications in Nonlinear Science and
  Numerical Simulation* 136 (2024), 108100, <https://doi.org/10.1016/j.cnsns.2024.108100>.
  Preprint version: arXiv:2209.08612 (2022), Section 2 (the intensity (6), the baseline (A1) and
  the assumption (A2) on `Q`), Section 3 ((A3), (A4) and the Markov assumption) and Theorem 4,
  <https://doi.org/10.48550/arXiv.2209.08612>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StateDependentHawkesEpidemicWanted

open Filter MeasureTheory ProbabilityTheory Set

variable {Ω : Type*}

/-- The baseline intensity `λ^∞(i, ρ) = λ₀ + i log α + ρ log β` of the state-dependent Hawkes
epidemic, at `i` currently infected and `ρ` recovered individuals (assumption (A1) of the
source). -/
noncomputable def baselineIntensity (lam0 α β : ℝ) (i ρ : ℕ) : ℝ :=
  lam0 + i * Real.log α + ρ * Real.log β

/-- The counting process `t ↦ #{n | T n ≤ t}` of a sequence `T` of event times. -/
noncomputable def eventCount (T : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  {n | T n ω ≤ t}.ncard

/-- The self-exciting part `∫₀ᵗ Q_s e^{-r(t-s)} dC_s = ∑_{n : T n ≤ t} Q n e^{-r(t - T n)}` of the
intensity, for infection times `T` with quarantine levels `Qm` and reversion coefficient `r`. -/
noncomputable def selfExcitation (r : ℝ) (T Qm : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' n, if T n ω ≤ t then Qm n ω * Real.exp (-r * (t - T n ω)) else 0

/-- The transform `M_Q(s) = E[e^{-sQ}]` of the quarantine level `Q`. -/
noncomputable def markTransform (Qlaw : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ q, Real.exp (-s * q) ∂Qlaw

/-- The joint transform `φ(t, z, w, s) = E[z^{I_t} w^{R_t} e^{-sΛ_t}]` of the number `I_t` of
infected individuals, the number `R_t` of recovered ones and the intensity `Λ_t`. -/
noncomputable def jointTransform {m0 : MeasurableSpace Ω} (P : Measure Ω) (I R : ℝ → Ω → ℕ)
    (Λ : ℝ → Ω → ℝ) (t : ℝ) (z w : ℂ) (s : ℝ) : ℂ :=
  ∫ ω, z ^ I t ω * w ^ R t ω * Complex.exp (-(s : ℂ) * (Λ t ω : ℂ)) ∂P

/-- **Generating-function PDE for a state-dependent Hawkes epidemic** (Chávez Casillas,
Theorem 4). Let `λ₀, r, μ > 0`, `α > 1` and `β ≥ 1`, let the quarantine levels have law `Qlaw`
with `Qlaw {q | q ≤ 0} = 0` and a moment generating function finite near `0`, and let `i₀` be the
number of individuals infected at time `0`. Let `T` and `S` be the infection and recovery times:
strictly increasing positive sequences tending to infinity, with no time common to both (`hTS`).
Let `R = eventCount S` be the recovered count, let the infected count `I` satisfy
`I = i₀ + eventCount T - R`, let the intensity be
`Λ_t = λ^∞(I_t, R_t) + ∑_{n : T_n ≤ t} Q_n e^{-r(t - T_n)}`, and let `𝓕` be a filtration for which
the marked infection process has compensator `Λ_t dt ⊗ Qlaw` (`hmark`: for every bounded
measurable `g`, `∑_{n : T_n ≤ t} g(Q_n) - E[g(Q)] ∫₀ᵗ Λ` is a martingale) and the recoveries have
intensity `μ I_t` (`hrec`). Then the joint transform
`φ(t, z, w, s) = E[z^{I_t} w^{R_t} e^{-sΛ_t}]` satisfies
`φ(0, z, w, s) = z^{i₀} e^{-s(λ₀ + i₀ log α)}`, and for `t > 0`, `‖z‖ < 1`, `‖w‖ < 1` and `s > 0`
it has partial derivatives `∂_t φ`, `∂_s φ`, `∂_z φ` and `∂_w φ` at `(t, z, w, s)` with

`∂_t φ + [rs - 1 + α^{-s} M_Q(s) z] ∂_s φ + [(μ + rs log α) z - μ (α/β)^s w] ∂_z φ
  + [rs log β] w ∂_w φ = -λ₀ r s φ`,

where `M_Q(s) = E[e^{-sQ}]`. The source does not prove the restriction of the domain: it states
the PDE for `|z| ≤ 1` and `|w| ≤ 1`, and the derivatives in `z` and `w` are taken here on the open
unit disc, those in `t` and `s` at positive times and positive `s`, where they are two-sided. The
source also allows `0 < β < 1` with the process stopped before the baseline becomes negative,
which is a different process and is not covered. `_hlam0`, `_hr`, `_hmu` and `_hQmgf` are the
source's assumptions on the parameters and on the law of `Q`, which the identity does not need.

Source: Jonathan A. Chávez Casillas, "A stochastic model for the early stages of highly
contagious epidemics by using a state-dependent point process", Communications in Nonlinear
Science and Numerical Simulation 136 (2024), 108100, Theorem 4 (arXiv:2209.08612, Section 2
and Theorem 4). -/
theorem_wanted jointTransform_pde_stateDependentHawkes {m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0) (Qlaw : Measure ℝ) [IsProbabilityMeasure Qlaw]
    (lam0 r mu α β : ℝ) (i₀ : ℕ) (T S Qm : ℕ → Ω → ℝ) (I R : ℝ → Ω → ℕ) (Λ : ℝ → Ω → ℝ)
    (_hlam0 : 0 < lam0) (_hr : 0 < r) (_hmu : 0 < mu) (hα : 1 < α) (hβ : 1 ≤ β)
    (hQ0 : Qlaw {q : ℝ | q ≤ 0} = 0)
    (_hQmgf : ∃ ε > 0, ∀ u ∈ Ioo (-ε) ε, Integrable (fun q => Real.exp (u * q)) Qlaw)
    (hTmono : ∀ ω, StrictMono fun n => T n ω) (hTpos : ∀ n ω, 0 < T n ω)
    (hTtop : ∀ ω, Tendsto (fun n => T n ω) atTop atTop)
    (hSmono : ∀ ω, StrictMono fun n => S n ω) (hSpos : ∀ n ω, 0 < S n ω)
    (hStop : ∀ ω, Tendsto (fun n => S n ω) atTop atTop)
    (hTS : ∀ n k ω, T n ω ≠ S k ω)
    (hR : ∀ t ω, R t ω = eventCount S t ω)
    (hI : ∀ t ω, (I t ω : ℤ) = i₀ + eventCount T t ω - R t ω)
    (hΛ : ∀ t ω, Λ t ω = baselineIntensity lam0 α β (I t ω) (R t ω) + selfExcitation r T Qm t ω)
    (hmark : ∀ (g : ℝ → ℝ) (Cg : ℝ), Measurable g → (∀ q, |g q| ≤ Cg) →
      Martingale (fun t ω => (∑' n, if T n ω ≤ t then g (Qm n ω) else 0) -
        (∫ q, g q ∂Qlaw) * ∫ u in Ioc 0 t, Λ u ω ∂volume) 𝓕 P)
    (hrec : Martingale
      (fun t ω => (R t ω : ℝ) - mu * ∫ u in Ioc 0 t, (I u ω : ℝ) ∂volume) 𝓕 P) :
    (∀ (z w : ℂ) (s : ℝ), jointTransform P I R Λ 0 z w s =
        z ^ i₀ * Complex.exp (-(s : ℂ) * ((lam0 + i₀ * Real.log α : ℝ) : ℂ))) ∧
    ∀ t : ℝ, 0 < t → ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → ∀ s : ℝ, 0 < s →
      ∃ dt ds dz dw : ℂ,
        HasDerivAt (fun τ : ℝ => jointTransform P I R Λ τ z w s) dt t ∧
        HasDerivAt (fun v : ℝ => jointTransform P I R Λ t z w v) ds s ∧
        HasDerivAt (fun ζ : ℂ => jointTransform P I R Λ t ζ w s) dz z ∧
        HasDerivAt (fun ξ : ℂ => jointTransform P I R Λ t z ξ s) dw w ∧
        dt + (((r * s - 1 : ℝ) : ℂ) + ((α ^ (-s) * markTransform Qlaw s : ℝ) : ℂ) * z) * ds +
            (((mu + r * s * Real.log α : ℝ) : ℂ) * z - ((mu * (α / β) ^ s : ℝ) : ℂ) * w) * dz +
            ((r * s * Real.log β : ℝ) : ℂ) * w * dw =
          -((lam0 * r * s : ℝ) : ℂ) * jointTransform P I R Λ t z w s

end WantedExt.Biology.Epidemiology.StateDependentHawkesEpidemicWanted
