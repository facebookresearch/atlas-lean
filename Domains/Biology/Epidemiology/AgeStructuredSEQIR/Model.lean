/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An age-structured SEQIR model: steady states, reproduction number, Lyapunov functional

Kumar and Abbas (2020) model an epidemic in a population with stationary age density `U`, in
which exposed individuals develop symptoms at rate `μ₁` or are quarantined at rate `q₁`,
quarantined individuals become infectious at rate `γ₁` or recover at rate `γ₂`, and infectious
individuals recover at rate `γ`. The fractions `s, e, q, i` of susceptible, exposed, quarantined
and infectious individuals of age `a` at time `t` solve, along cohorts,

`(∂_t + ∂_a) s = -φ s`, `(∂_t + ∂_a) e = φ s - (μ₁ + q₁) e`,
`(∂_t + ∂_a) q = q₁ e - (γ₁ + γ₂) q`, `(∂_t + ∂_a) i = μ₁ e + γ₁ q - γ i`,

with `s = 1` and `e = q = i = 0` at age `0` and the force of infection
`φ(a, t) = ∫₀^∞ k₁(a) k₂(σ) U(σ) i(σ, t) dσ` of a separable contact kernel
`k(a, σ) = k₁(a) k₂(σ)` (their Eq. (2.3)).

## Main definitions

* `Rates`: the rates `μ₁, q₁, γ₁, γ₂, γ`.
* `IsSteadyState`: the steady-state equations in age (their Eq. (3.1)).
* `exposedProfile`, `quarantinedProfile`, `infectiousProfile`: their formulas (3.3)–(3.5) for
  the steady-state fractions when the force of infection is `h k₁`, divided by `h`.
* `reproductionFunctional`: `F(h) = ∫₀^∞ k₂ U î_h`, the right-hand side of their Eq. (3.10);
  they define `R₀` as `F(0)` (their Eq. (3.11)).
* `directReproduction`, `quarantineReproduction`: the two terms `𝓡₁` and `𝓡₂` of their formula
  (3.26) for `R₀`, the first carrying the rate `μ₁` of `E → I`, the second the rates `q₁` of
  `E → Q` and `γ₁` of `Q → I`.
* `IsSolution`: classical solutions of the model.
* `lyapunovFunctional`: `V(t) = ∫₀^∞ (α₁ e + α₂ q + α₃ i) da` (their Eq. (3.12)), with the weights
  `lyapunovWeight₁`, `lyapunovWeight₂`, `lyapunovWeight₃` (their Eqs. (3.17), (3.18), (3.21)).

## Main results

* `isSteadyState_iff`, `isSteadyState_endemic_iff`: steady states are the profiles of the roots
  of `h = h F(h)`, the endemic ones those of `h > 0` with `F(h) = 1`.
* `reproductionFunctional_zero_of_nonneg`: `R₀ = F(0) = 𝓡₁ + 𝓡₂`.
* `integral_mul_lyapunovWeight₁`: `∫₀^∞ k₁ α₁ = F(0)`, by exchanging the order of integration.
* `hasDerivAt_lyapunovFunctional`: `V̇ = (∫₀^∞ α₁ s k₁ - 1) ∫₀^∞ k₂ i U ≤ (R₀ - 1) ∫₀^∞ k₂ i U`
  along solutions.
* `reproduction_of_constant`: the closed forms of `𝓡₁`, `𝓡₂` for constant mortality and
  homogeneous mixing.

`Domains.Biology.Epidemiology.AgeStructuredSEQIR.ReproductionNumber` collects them in one
statement.

## Conventions

* The age density `U` and the mixing factors `k₁, k₂` are continuous on `ℝ`, nonnegative on
  `[0, ∞)`, and `k₂ U` is integrable on `(0, ∞)`. Only their values at ages `a ≥ 0` enter, so a
  function continuous on `[0, ∞)` can be extended by its value at `0`. Kumar and Abbas take for `U`
  the stationary age density `U(a) = β₀ e^{-∫₀ᵃ μ}` of a locally integrable mortality `μ` with
  `∫₀^∞ μ = ∞` (their Section 2).
* Fractions are functions of age (and time) on `ℝ`; only their values at ages `a ≥ 0` enter.
  Derivatives in age are taken at ages `a > 0`, with continuity at age `0` from the right.
* `hasDerivAt_lyapunovFunctional` computes `V̇` for solutions with values in `[0, 1]` and bounded
  time derivatives of `e, q, i`, when `α₃` is integrable on `(0, ∞)`, as it is when `γ > 0`
  (`integrableOn_lyapunovWeight₃_of_pos`). Under these conditions it differentiates under the
  integral sign and integrates by parts in age, as the source does without stating conditions.
* In the bound on `V̇` the weight is `k₂`, as the source's Eqs. (3.20)–(3.21) give; its
  Eqs. (3.22) and (3.30) print `k₁`.

## References

* M. Kumar, S. Abbas, *Analysis of steady state solutions to an age structured SEQIR model with
  optimal vaccination*, arXiv:2012.10068 (2020), Sections 2 and 3; Math. Methods Appl. Sci.
  45(17) (2022), 10718–10735.
-/

-- The stationary age density `U(a) = β₀ e^{-∫₀ᵃ μ}` of a locally integrable mortality `μ ≥ 0`
-- with finite life expectancy `1 / β₀`, extended to negative ages by its value at `0`, is
-- continuous and nonnegative, and `k₂ U` is integrable on `(0, ∞)` when `k₂` is bounded, since
-- `∫₀^∞ U = 1`.

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.AgeStructuredSEQIR

/-! ### Linear cohort equations -/

-- `∫₀ᵃ f(y) e^{c (y - a)} dy = e^{-c a} ∫₀ᵃ f(y) e^{c y} dy`.
private theorem cohort_eq_exp_mul (f : ℝ → ℝ) (c a : ℝ) :
    ∫ y in 0..a, f y * exp (c * (y - a)) = exp (-(c * a)) * ∫ y in 0..a, f y * exp (c * y) := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext y
  rw [show c * (y - a) = c * y + -(c * a) by ring, exp_add]
  ring

-- The solution of `x' = f - c x`, `x(0) = 0`, has derivative `f a - c x a` at every `a`.
private theorem hasDerivAt_cohort {f : ℝ → ℝ} (hf : Continuous f) (c a : ℝ) :
    HasDerivAt (fun a => ∫ y in 0..a, f y * exp (c * (y - a)))
      (f a - c * ∫ y in 0..a, f y * exp (c * (y - a))) a := by
  have hcont : Continuous fun y => f y * exp (c * y) := by fun_prop
  have hI := (hcont.integral_hasStrictDerivAt 0 a).hasDerivAt
  have hE : HasDerivAt (fun a => exp (-(c * a))) (exp (-(c * a)) * (-c)) a := by
    simpa using ((hasDerivAt_id a).const_mul c).neg.exp
  have h := hE.mul hI
  simp_rw [cohort_eq_exp_mul]
  convert h using 1
  have hEe : exp (-(c * a)) * exp (c * a) = 1 := by rw [← exp_add]; simp
  linear_combination (-(f a)) * hEe

-- Continuity of the solution of `x' = f - c x`, `x(0) = 0`.
private theorem continuous_cohort {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous fun a => ∫ y in 0..a, f y * exp (c * (y - a)) :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_cohort hf c a).continuousAt

-- A function continuous on `[0, ∞)` with zero derivative on `(0, ∞)` is constant there.
private theorem eq_of_hasDerivAt_zero {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hd : ∀ a, 0 < a → HasDerivAt w 0 a) {a : ℝ} (ha : 0 ≤ a) : w a = w 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ => (0 : ℝ)) ha
    (hw.mono Icc_subset_Ici_self) fun x hx => hd x hx.1
  have : (w a - w 0) / (a - 0) = 0 := hc.symm
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · linarith

-- Uniqueness: a solution of `x' = f - c x` on `(0, ∞)`, continuous on `[0, ∞)` with `x(0) = 0`,
-- is `∫₀ᵃ f(y) e^{c (y - a)} dy` on `[0, ∞)`.
private theorem eq_cohort_of_hasDerivAt {f x : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hx : ContinuousOn x (Ici 0)) (hx0 : x 0 = 0)
    (hd : ∀ a, 0 < a → HasDerivAt x (f a - c * x a) a) {a : ℝ} (ha : 0 ≤ a) :
    x a = ∫ y in 0..a, f y * exp (c * (y - a)) := by
  let g : ℝ → ℝ := fun a => ∫ y in 0..a, f y * exp (c * (y - a))
  let w : ℝ → ℝ := fun a => (x a - g a) * exp (c * a)
  have hwc : ContinuousOn w (Ici 0) :=
    (hx.sub (continuous_cohort hf c).continuousOn).mul (by fun_prop)
  have hwd : ∀ a, 0 < a → HasDerivAt w 0 a := by
    intro a ha
    have h1 := (hd a ha).sub (hasDerivAt_cohort hf c a)
    have h2 : HasDerivAt (fun a => exp (c * a)) (exp (c * a) * c) a := by
      simpa using ((hasDerivAt_id a).const_mul c).exp
    convert h1.mul h2 using 1
    simp only [Pi.sub_apply]
    ring
  have := eq_of_hasDerivAt_zero hwc hwd ha
  simp only [w, g, hx0, intervalIntegral.integral_same, sub_zero, mul_zero, zero_mul] at this
  have hpos : exp (c * a) ≠ 0 := (exp_pos _).ne'
  have := (mul_eq_zero.1 this).resolve_right hpos
  linarith

/-! ### The model -/

/-- **Rates of the age-structured SEQIR model** (Kumar and Abbas 2020, Section 2): exposed
individuals develop symptoms (become infectious) at rate `μ₁` or are quarantined at rate `q₁`,
quarantined individuals become infectious at rate `γ₁` or recover at rate `γ₂`, and infectious
individuals recover at rate `γ`. Rates are per unit of time (and of age). -/
structure Rates where
  /-- Rate at which exposed individuals develop symptoms and become infectious. -/
  μ₁ : ℝ
  /-- Rate at which exposed individuals are quarantined. -/
  q₁ : ℝ
  /-- Rate at which quarantined individuals become infectious. -/
  γ₁ : ℝ
  /-- Rate at which quarantined individuals recover. -/
  γ₂ : ℝ
  /-- Rate at which infectious individuals recover. -/
  γ : ℝ

-- The **force of infection** at age `a` with separable mixing `k(a, σ) = k₁(a) k₂(σ)`, when the
-- infectious fraction at age `σ` is `i σ` and the age density is `U`:
-- `φ(a) = ∫₀^∞ k₁(a) k₂(σ) U(σ) i(σ) dσ` (Kumar and Abbas 2020, Section 2 and Eq. (3.1)). Lean's
-- integral is `0` when the integrand is not integrable.
noncomputable def forceOfInfection (U k₁ k₂ i : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ σ in Ioi 0, k₁ a * k₂ σ * U σ * i σ

/-- **Steady states of the age-structured SEQIR model** (Kumar and Abbas 2020, Eq. (3.1)): age
profiles `s, e, q, i` of the susceptible, exposed, quarantined and infectious fractions, continuous
at age `0` from the right, with `s(0) = 1`, `e(0) = q(0) = i(0) = 0` and, at every age `a > 0`,
`s' = -φ s`, `e' = φ s - (μ₁ + q₁) e`, `q' = q₁ e - (γ₁ + γ₂) q`, `i' = μ₁ e + γ₁ q - γ i`, where
`φ = forceOfInfection U k₁ k₂ i`, that is `φ(a) = ∫₀^∞ k₁(a) k₂(σ) U(σ) i(σ) dσ`. The recovered
fraction is `r = 1 - s - e - q - i`. -/
structure IsSteadyState (p : Rates) (U k₁ k₂ s e q i : ℝ → ℝ) : Prop where
  s_zero : s 0 = 1
  e_zero : e 0 = 0
  q_zero : q 0 = 0
  i_zero : i 0 = 0
  continuousWithinAt_s : ContinuousWithinAt s (Ici 0) 0
  continuousWithinAt_e : ContinuousWithinAt e (Ici 0) 0
  continuousWithinAt_q : ContinuousWithinAt q (Ici 0) 0
  continuousWithinAt_i : ContinuousWithinAt i (Ici 0) 0
  hasDerivAt_s : ∀ a, 0 < a → HasDerivAt s (-(forceOfInfection U k₁ k₂ i a * s a)) a
  hasDerivAt_e : ∀ a, 0 < a →
    HasDerivAt e (forceOfInfection U k₁ k₂ i a * s a - (p.μ₁ + p.q₁) * e a) a
  hasDerivAt_q : ∀ a, 0 < a → HasDerivAt q (p.q₁ * e a - (p.γ₁ + p.γ₂) * q a) a
  hasDerivAt_i : ∀ a, 0 < a → HasDerivAt i (p.μ₁ * e a + p.γ₁ * q a - p.γ * i a) a

-- `exp (-∫₀ᵃ h k₁)`: Kumar and Abbas's formula for the susceptible fraction at age `a` of a
-- steady state whose force of infection is `h k₁` (their Eq. (3.2)).
noncomputable def susceptibleProfile (k₁ : ℝ → ℝ) (h a : ℝ) : ℝ :=
  exp (-∫ z in 0..a, h * k₁ z)

/-- **Exposed profile of the age-structured SEQIR model.**
`ê_h(a) = ∫₀ᵃ k₁(y) e^{-∫₀ʸ h k₁} e^{(μ₁ + q₁)(y - a)} dy`: Kumar and Abbas's formula for the
exposed fraction at age `a` of a steady state whose force of infection is `h k₁`, divided by `h`
(their Eq. (3.3), as in Eq. (3.10)). -/
noncomputable def exposedProfile (p : Rates) (k₁ : ℝ → ℝ) (h a : ℝ) : ℝ :=
  ∫ y in 0..a, k₁ y * susceptibleProfile k₁ h y * exp ((p.μ₁ + p.q₁) * (y - a))

/-- **Quarantined profile of the age-structured SEQIR model.**
`q̂_h(a) = ∫₀ᵃ q₁ ê_h(η) e^{(γ₁ + γ₂)(η - a)} dη`, with `ê_h = exposedProfile p k₁ h`: Kumar and
Abbas's formula for the quarantined fraction at age `a` of a steady state whose force of infection
is `h k₁`, divided by `h` (their Eq. (3.4)). -/
noncomputable def quarantinedProfile (p : Rates) (k₁ : ℝ → ℝ) (h a : ℝ) : ℝ :=
  ∫ η in 0..a, p.q₁ * exposedProfile p k₁ h η * exp ((p.γ₁ + p.γ₂) * (η - a))

/-- **Infectious profile of the age-structured SEQIR model.**
`î_h(a) = ∫₀ᵃ (μ₁ ê_h(σ) + γ₁ q̂_h(σ)) e^{γ (σ - a)} dσ`, with `ê_h = exposedProfile p k₁ h` and
`q̂_h = quarantinedProfile p k₁ h`: Kumar and Abbas's formula for the infectious fraction at age
`a` of a steady state whose force of infection is `h k₁`, divided by `h` (their Eq. (3.5)). -/
noncomputable def infectiousProfile (p : Rates) (k₁ : ℝ → ℝ) (h a : ℝ) : ℝ :=
  ∫ σ in 0..a, (p.μ₁ * exposedProfile p k₁ h σ + p.γ₁ * quarantinedProfile p k₁ h σ) *
    exp (p.γ * (σ - a))

/-- **Reproduction functional of the age-structured SEQIR model.**
`F(h) = ∫₀^∞ k₂(b) U(b) î_h(b) db`, with `î_h = infectiousProfile p k₁ h`: the right-hand side of
Kumar and Abbas's Eq. (3.10). They define the basic reproduction number `R₀` as `F(0)` (their
Eq. (3.11)). -/
noncomputable def reproductionFunctional (p : Rates) (U k₁ k₂ : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ b in Ioi 0, k₂ b * U b * infectiousProfile p k₁ h b

/-- **Direct-progression part of R₀ in the age-structured SEQIR model.**
`𝓡₁ = ∫₀^∞ k₂(b) U(b) e^{-γ b} ∫₀ᵇ μ₁ e^{(γ - μ₁ - q₁) σ} ∫₀^σ k₁(y) e^{(μ₁ + q₁) y} dy dσ db`:
the first term of Kumar and Abbas's formula (3.26) for the basic reproduction number, the term
that carries the rate `μ₁` of `E → I`. -/
noncomputable def directReproduction (p : Rates) (U k₁ k₂ : ℝ → ℝ) : ℝ :=
  ∫ b in Ioi 0, k₂ b * U b * exp (-(p.γ * b)) *
    ∫ σ in 0..b, p.μ₁ * exp ((p.γ - p.μ₁ - p.q₁) * σ) *
      ∫ y in 0..σ, k₁ y * exp ((p.μ₁ + p.q₁) * y)

/-- **Quarantine-route part of R₀ in the age-structured SEQIR model.**
`𝓡₂ = ∫₀^∞ k₂(x) U(x) e^{-γ x} ∫₀ˣ γ₁ e^{(γ - γ₁ - γ₂) y} ∫₀ʸ q₁ e^{(γ₁ + γ₂ - μ₁ - q₁) z}
∫₀ᶻ k₁(a) e^{(μ₁ + q₁) a} da dz dy dx`: the second term of Kumar and Abbas's formula (3.26) for
the basic reproduction number, the term that carries the rates `q₁` of `E → Q` and `γ₁` of
`Q → I`, written as the first term of their Eq. (3.27), where it is named `𝓡₁`. -/
noncomputable def quarantineReproduction (p : Rates) (U k₁ k₂ : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, k₂ x * U x * exp (-(p.γ * x)) *
    ∫ y in 0..x, p.γ₁ * exp ((p.γ - p.γ₁ - p.γ₂) * y) *
      ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
        ∫ a in 0..z, k₁ a * exp ((p.μ₁ + p.q₁) * a)

/-! ### Steady states -/

variable {p : Rates} {U k₁ k₂ : ℝ → ℝ}

-- The recovered fraction `r = 1 - s - e - q - i` of a steady state vanishes at age `0` and solves
-- `r' = γ i + γ₂ q` at ages `a > 0` (Kumar and Abbas 2020, Eq. (3.1)).
theorem IsSteadyState.hasDerivAt_recovered {s e q i : ℝ → ℝ}
    (st : IsSteadyState p U k₁ k₂ s e q i) :
    1 - s 0 - e 0 - q 0 - i 0 = 0 ∧ ∀ a, 0 < a →
      HasDerivAt (fun a => 1 - s a - e a - q a - i a) (p.γ * i a + p.γ₂ * q a) a := by
  refine ⟨by rw [st.s_zero, st.e_zero, st.q_zero, st.i_zero]; ring, fun a ha => ?_⟩
  have h := ((((hasDerivAt_const a (1 : ℝ)).sub (st.hasDerivAt_s a ha)).sub
    (st.hasDerivAt_e a ha)).sub (st.hasDerivAt_q a ha)).sub (st.hasDerivAt_i a ha)
  convert h using 1
  ring

-- The force of infection is `k₁(a)` times `∫ k₂ U i`.
theorem forceOfInfection_eq (U k₁ k₂ i : ℝ → ℝ) (a : ℝ) :
    forceOfInfection U k₁ k₂ i a = k₁ a * ∫ σ in Ioi 0, k₂ σ * U σ * i σ := by
  rw [forceOfInfection, ← integral_const_mul]
  congr 1
  funext σ
  ring

theorem susceptibleProfile_eq (k₁ : ℝ → ℝ) (h a : ℝ) :
    susceptibleProfile k₁ h a = exp (-(h * ∫ z in 0..a, k₁ z)) := by
  rw [susceptibleProfile, intervalIntegral.integral_const_mul]

theorem hasDerivAt_susceptibleProfile (hk₁ : Continuous k₁) (h a : ℝ) :
    HasDerivAt (susceptibleProfile k₁ h) (-(h * k₁ a * susceptibleProfile k₁ h a)) a := by
  have hI : HasDerivAt (fun a => ∫ z in 0..a, h * k₁ z) (h * k₁ a) a :=
    ((continuous_const.mul hk₁).integral_hasStrictDerivAt 0 a).hasDerivAt
  have := hI.neg.exp
  rw [show susceptibleProfile k₁ h = fun a => exp (-∫ z in 0..a, h * k₁ z) from rfl]
  convert this using 1
  simp only [Pi.neg_apply]
  ring

theorem continuous_susceptibleProfile (hk₁ : Continuous k₁) (h : ℝ) :
    Continuous (susceptibleProfile k₁ h) :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_susceptibleProfile hk₁ h a).continuousAt

theorem continuous_exposedProfile (hk₁ : Continuous k₁) (h : ℝ) :
    Continuous (exposedProfile p k₁ h) :=
  continuous_cohort (hk₁.mul (continuous_susceptibleProfile hk₁ h)) _

theorem hasDerivAt_exposedProfile (hk₁ : Continuous k₁) (h a : ℝ) :
    HasDerivAt (exposedProfile p k₁ h)
      (k₁ a * susceptibleProfile k₁ h a - (p.μ₁ + p.q₁) * exposedProfile p k₁ h a) a :=
  hasDerivAt_cohort (hk₁.mul (continuous_susceptibleProfile hk₁ h)) _ a

theorem continuous_quarantinedProfile (hk₁ : Continuous k₁) (h : ℝ) :
    Continuous (quarantinedProfile p k₁ h) :=
  continuous_cohort (continuous_const.mul (continuous_exposedProfile hk₁ h)) _

theorem hasDerivAt_quarantinedProfile (hk₁ : Continuous k₁) (h a : ℝ) :
    HasDerivAt (quarantinedProfile p k₁ h)
      (p.q₁ * exposedProfile p k₁ h a - (p.γ₁ + p.γ₂) * quarantinedProfile p k₁ h a) a :=
  hasDerivAt_cohort (continuous_const.mul (continuous_exposedProfile hk₁ h)) _ a

theorem continuous_infectiousProfile (hk₁ : Continuous k₁) (h : ℝ) :
    Continuous (infectiousProfile p k₁ h) :=
  continuous_cohort ((continuous_const.mul (continuous_exposedProfile hk₁ h)).add
    (continuous_const.mul (continuous_quarantinedProfile hk₁ h))) _

theorem hasDerivAt_infectiousProfile (hk₁ : Continuous k₁) (h a : ℝ) :
    HasDerivAt (infectiousProfile p k₁ h)
      (p.μ₁ * exposedProfile p k₁ h a + p.γ₁ * quarantinedProfile p k₁ h a -
        p.γ * infectiousProfile p k₁ h a) a :=
  hasDerivAt_cohort ((continuous_const.mul (continuous_exposedProfile hk₁ h)).add
    (continuous_const.mul (continuous_quarantinedProfile hk₁ h))) _ a

-- `ContinuousOn` on `[0, ∞)` from right continuity at `0` and derivatives on `(0, ∞)`.
private theorem continuousOn_Ici_of_hasDerivAt {x x' : ℝ → ℝ} (h0 : ContinuousWithinAt x (Ici 0) 0)
    (hd : ∀ a, 0 < a → HasDerivAt x (x' a) a) : ContinuousOn x (Ici 0) := by
  intro a ha
  rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha
  · exact h0
  · exact (hd a ha).continuousAt.continuousWithinAt

-- The susceptible fraction of a steady state with force of infection `H k₁`.
private theorem eq_susceptibleProfile {s : ℝ → ℝ} (hk₁ : Continuous k₁) (H : ℝ)
    (h0 : ContinuousWithinAt s (Ici 0) 0) (hs0 : s 0 = 1)
    (hd : ∀ a, 0 < a → HasDerivAt s (-(k₁ a * H * s a)) a) {a : ℝ} (ha : 0 ≤ a) :
    s a = susceptibleProfile k₁ H a := by
  let w : ℝ → ℝ := fun a => s a * exp (∫ z in 0..a, H * k₁ z)
  have hI : ∀ a, HasDerivAt (fun a => ∫ z in 0..a, H * k₁ z) (H * k₁ a) a := fun a =>
    ((continuous_const.mul hk₁).integral_hasStrictDerivAt 0 a).hasDerivAt
  have hwc : ContinuousOn w (Ici 0) :=
    (continuousOn_Ici_of_hasDerivAt h0 hd).mul
      (Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun a =>
        (hI a).continuousAt)).continuousOn
  have hwd : ∀ a, 0 < a → HasDerivAt w 0 a := by
    intro a ha
    convert (hd a ha).mul (hI a).exp using 1
    ring
  have := eq_of_hasDerivAt_zero hwc hwd ha
  simp only [w, hs0, intervalIntegral.integral_same, exp_zero, mul_one] at this
  rw [susceptibleProfile, exp_neg]
  exact eq_inv_of_mul_eq_one_left this

-- **Steady states of the age-structured SEQIR model** (Kumar and Abbas 2020, Eqs. (3.1)–(3.10)).
-- For continuous `k₁`, let `H = ∫₀^∞ k₂ U i`. Then `s, e, q, i` form a steady state iff
-- `H = 0` or `F(H) = 1`, and on `[0, ∞)` the profiles are those of the force of infection `H k₁`:
-- `s = susceptibleProfile k₁ H`, `e = H ê_H`, `q = H q̂_H`, `i = H î_H`.
theorem isSteadyState_iff (hk₁ : Continuous k₁) {s e q i : ℝ → ℝ} {H : ℝ}
    (hH : H = ∫ σ in Ioi 0, k₂ σ * U σ * i σ) :
    IsSteadyState p U k₁ k₂ s e q i ↔
      ((H = 0 ∨ reproductionFunctional p U k₁ k₂ H = 1) ∧
        ∀ a, 0 ≤ a → s a = susceptibleProfile k₁ H a ∧ e a = H * exposedProfile p k₁ H a ∧
          q a = H * quarantinedProfile p k₁ H a ∧ i a = H * infectiousProfile p k₁ H a) := by
  have hφ : ∀ a, forceOfInfection U k₁ k₂ i a = k₁ a * H := fun a => by
    rw [forceOfInfection_eq, hH]
  -- `H = H F(H)` as soon as `i = H î_H` on `[0, ∞)`.
  have hfix : (∀ a, 0 ≤ a → i a = H * infectiousProfile p k₁ H a) →
      H = H * reproductionFunctional p U k₁ k₂ H := by
    intro hi
    calc H = ∫ σ in Ioi 0, k₂ σ * U σ * i σ := hH
      _ = ∫ σ in Ioi 0, H * (k₂ σ * U σ * infectiousProfile p k₁ H σ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
        rw [hi σ (le_of_lt hσ)]
        ring
      _ = H * reproductionFunctional p U k₁ k₂ H := by
        rw [integral_const_mul, reproductionFunctional]
  constructor
  · intro st
    have hs : ∀ a, 0 ≤ a → s a = susceptibleProfile k₁ H a := fun a ha =>
      eq_susceptibleProfile hk₁ H st.continuousWithinAt_s st.s_zero
        (fun a ha => by simpa [hφ] using st.hasDerivAt_s a ha) ha
    have he : ∀ a, 0 ≤ a → e a = H * exposedProfile p k₁ H a := by
      intro a ha
      have hf : Continuous fun y => H * k₁ y * susceptibleProfile k₁ H y :=
        (continuous_const.mul hk₁).mul (continuous_susceptibleProfile hk₁ H)
      rw [eq_cohort_of_hasDerivAt hf (continuousOn_Ici_of_hasDerivAt st.continuousWithinAt_e
        st.hasDerivAt_e) st.e_zero (fun b hb => ?_) ha, exposedProfile,
        ← intervalIntegral.integral_const_mul]
      · congr 1
        funext y
        ring
      · convert st.hasDerivAt_e b hb using 1
        rw [hφ, hs b (le_of_lt hb)]
        ring
    have hq : ∀ a, 0 ≤ a → q a = H * quarantinedProfile p k₁ H a := by
      intro a ha
      have hf : Continuous fun y => p.q₁ * (H * exposedProfile p k₁ H y) :=
        continuous_const.mul (continuous_const.mul (continuous_exposedProfile hk₁ H))
      rw [eq_cohort_of_hasDerivAt hf (continuousOn_Ici_of_hasDerivAt st.continuousWithinAt_q
        st.hasDerivAt_q) st.q_zero (fun b hb => ?_) ha, quarantinedProfile,
        ← intervalIntegral.integral_const_mul]
      · congr 1
        funext y
        ring
      · convert st.hasDerivAt_q b hb using 1
        rw [he b (le_of_lt hb)]
    have hi : ∀ a, 0 ≤ a → i a = H * infectiousProfile p k₁ H a := by
      intro a ha
      have hf : Continuous fun y => p.μ₁ * (H * exposedProfile p k₁ H y) +
          p.γ₁ * (H * quarantinedProfile p k₁ H y) :=
        (continuous_const.mul (continuous_const.mul (continuous_exposedProfile hk₁ H))).add
          (continuous_const.mul (continuous_const.mul (continuous_quarantinedProfile hk₁ H)))
      rw [eq_cohort_of_hasDerivAt hf (continuousOn_Ici_of_hasDerivAt st.continuousWithinAt_i
        st.hasDerivAt_i) st.i_zero (fun b hb => ?_) ha, infectiousProfile,
        ← intervalIntegral.integral_const_mul]
      · congr 1
        funext y
        ring
      · convert st.hasDerivAt_i b hb using 1
        rw [he b (le_of_lt hb), hq b (le_of_lt hb)]
    refine ⟨?_, fun a ha => ⟨hs a ha, he a ha, hq a ha, hi a ha⟩⟩
    have h := hfix hi
    by_cases h0 : H = 0
    · exact Or.inl h0
    · right
      have : H * 1 = H * reproductionFunctional p U k₁ k₂ H := by rw [mul_one]; exact h
      exact (mul_left_cancel₀ h0 this).symm
  · rintro ⟨-, hprof⟩
    -- On `(0, ∞)`, a neighbourhood of each `a > 0`, the fractions are the profiles.
    have hev : ∀ {x y : ℝ → ℝ}, (∀ a, 0 ≤ a → x a = y a) → ∀ a, 0 < a → x =ᶠ[𝓝 a] y :=
      fun hxy a ha => Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha) fun b hb => hxy b (le_of_lt hb)
    have hcw : ∀ {x y : ℝ → ℝ}, (∀ a, 0 ≤ a → x a = y a) → Continuous y →
        ContinuousWithinAt x (Ici 0) 0 := fun hxy hy =>
      (hy.continuousWithinAt).congr (fun b hb => hxy b hb) (hxy 0 le_rfl)
    have hs := fun a ha => (hprof a ha).1
    have he := fun a ha => (hprof a ha).2.1
    have hq := fun a ha => (hprof a ha).2.2.1
    have hi := fun a ha => (hprof a ha).2.2.2
    refine
      { s_zero := by rw [hs 0 le_rfl, susceptibleProfile]; simp
        e_zero := by rw [he 0 le_rfl, exposedProfile]; simp
        q_zero := by rw [hq 0 le_rfl, quarantinedProfile]; simp
        i_zero := by rw [hi 0 le_rfl, infectiousProfile]; simp
        continuousWithinAt_s := hcw hs (continuous_susceptibleProfile hk₁ H)
        continuousWithinAt_e := hcw he (continuous_const.mul (continuous_exposedProfile hk₁ H))
        continuousWithinAt_q := hcw hq
          (continuous_const.mul (continuous_quarantinedProfile hk₁ H))
        continuousWithinAt_i := hcw hi
          (continuous_const.mul (continuous_infectiousProfile hk₁ H))
        hasDerivAt_s := fun a ha => ?_
        hasDerivAt_e := fun a ha => ?_
        hasDerivAt_q := fun a ha => ?_
        hasDerivAt_i := fun a ha => ?_ }
    · refine ((hasDerivAt_susceptibleProfile hk₁ H a).congr_of_eventuallyEq
        (hev hs a ha)).congr_deriv ?_
      rw [hφ, hs a (le_of_lt ha)]
      ring
    · refine (((hasDerivAt_exposedProfile (p := p) hk₁ H a).const_mul H).congr_of_eventuallyEq
        (hev he a ha)).congr_deriv ?_
      rw [hφ, hs a (le_of_lt ha), he a (le_of_lt ha)]
      ring
    · refine (((hasDerivAt_quarantinedProfile (p := p) hk₁ H a).const_mul H).congr_of_eventuallyEq
        (hev hq a ha)).congr_deriv ?_
      rw [he a (le_of_lt ha), hq a (le_of_lt ha)]
      ring
    · refine (((hasDerivAt_infectiousProfile (p := p) hk₁ H a).const_mul H).congr_of_eventuallyEq
        (hev hi a ha)).congr_deriv ?_
      rw [he a (le_of_lt ha), hq a (le_of_lt ha), hi a (le_of_lt ha)]
      ring


theorem exposedProfile_nonneg (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a) (h : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ exposedProfile p k₁ h a :=
  intervalIntegral.integral_nonneg ha fun y hy =>
    mul_nonneg (mul_nonneg (hk₁0 y hy.1) (exp_pos _).le) (exp_pos _).le

theorem quarantinedProfile_nonneg (hq₁ : 0 ≤ p.q₁) (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a) (h : ℝ)
    {a : ℝ} (ha : 0 ≤ a) : 0 ≤ quarantinedProfile p k₁ h a :=
  intervalIntegral.integral_nonneg ha fun _ hy =>
    mul_nonneg (mul_nonneg hq₁ (exposedProfile_nonneg hk₁0 h hy.1)) (exp_pos _).le

theorem infectiousProfile_nonneg (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁) (hγ₁ : 0 ≤ p.γ₁)
    (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a) (h : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ infectiousProfile p k₁ h a :=
  intervalIntegral.integral_nonneg ha fun _ hy =>
    mul_nonneg (add_nonneg (mul_nonneg hμ₁ (exposedProfile_nonneg hk₁0 h hy.1))
      (mul_nonneg hγ₁ (quarantinedProfile_nonneg hq₁ hk₁0 h hy.1))) (exp_pos _).le

-- Endemic steady states (nonnegative infectious profile, not identically zero) are the profiles
-- of the levels `h > 0` with `F(h) = 1`.
theorem isSteadyState_endemic_iff (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁) (hγ₁ : 0 ≤ p.γ₁)
    (hk₁ : Continuous k₁) (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a) (hk₂0 : ∀ a, 0 ≤ a → 0 ≤ k₂ a)
    (hU0 : ∀ a, 0 ≤ a → 0 ≤ U a) {s e q i : ℝ → ℝ} :
    (IsSteadyState p U k₁ k₂ s e q i ∧ (∀ a, 0 ≤ a → 0 ≤ i a) ∧ ∃ a, 0 ≤ a ∧ i a ≠ 0) ↔
      ∃ h, 0 < h ∧ reproductionFunctional p U k₁ k₂ h = 1 ∧
        ∀ a, 0 ≤ a → s a = susceptibleProfile k₁ h a ∧ e a = h * exposedProfile p k₁ h a ∧
          q a = h * quarantinedProfile p k₁ h a ∧ i a = h * infectiousProfile p k₁ h a := by
  constructor
  · rintro ⟨st, hi0, a₀, ha₀, hia₀⟩
    obtain ⟨hdisj, hprof⟩ := (isSteadyState_iff (p := p) (U := U) (k₂ := k₂) hk₁ rfl).1 st
    set H := ∫ σ in Ioi 0, k₂ σ * U σ * i σ with hH
    have hH0 : 0 ≤ H := setIntegral_nonneg measurableSet_Ioi fun σ hσ =>
      mul_nonneg (mul_nonneg (hk₂0 σ (le_of_lt hσ)) (hU0 σ (le_of_lt hσ))) (hi0 σ (le_of_lt hσ))
    have hHne : H ≠ 0 := by
      intro h0
      apply hia₀
      rw [(hprof a₀ ha₀).2.2.2, h0, zero_mul]
    exact ⟨H, lt_of_le_of_ne hH0 (Ne.symm hHne), hdisj.resolve_left hHne, hprof⟩
  · rintro ⟨h, hh, hF, hprof⟩
    have hHi : h = ∫ σ in Ioi 0, k₂ σ * U σ * i σ := by
      calc h = h * reproductionFunctional p U k₁ k₂ h := by rw [hF, mul_one]
        _ = ∫ σ in Ioi 0, k₂ σ * U σ * i σ := by
          rw [reproductionFunctional, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
          rw [(hprof σ (le_of_lt hσ)).2.2.2]
          ring
    refine ⟨(isSteadyState_iff hk₁ hHi).2 ⟨Or.inr hF, hprof⟩, fun a ha => ?_, ?_⟩
    · rw [(hprof a ha).2.2.2]
      exact mul_nonneg hh.le (infectiousProfile_nonneg hμ₁ hq₁ hγ₁ hk₁0 h ha)
    · by_contra hall
      push Not at hall
      have : ∫ σ in Ioi 0, k₂ σ * U σ * i σ = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun σ hσ => by
          simp [hall σ (le_of_lt hσ)]]
        simp
      linarith

/-! ### The basic reproduction number -/

theorem susceptibleProfile_zero (k₁ : ℝ → ℝ) (a : ℝ) : susceptibleProfile k₁ 0 a = 1 := by
  simp [susceptibleProfile]

-- `ê₀(σ) = e^{-(μ₁ + q₁) σ} ∫₀^σ k₁(y) e^{(μ₁ + q₁) y} dy`.
theorem exposedProfile_zero (p : Rates) (k₁ : ℝ → ℝ) (σ : ℝ) :
    exposedProfile p k₁ 0 σ =
      exp (-((p.μ₁ + p.q₁) * σ)) * ∫ y in 0..σ, k₁ y * exp ((p.μ₁ + p.q₁) * y) := by
  rw [exposedProfile, cohort_eq_exp_mul]
  simp [susceptibleProfile_zero]

-- `q̂₀(y) = e^{-(γ₁ + γ₂) y} ∫₀ʸ q₁ e^{(γ₁ + γ₂ - μ₁ - q₁) z} ∫₀ᶻ k₁(a) e^{(μ₁ + q₁) a} da dz`.
theorem quarantinedProfile_zero (p : Rates) (k₁ : ℝ → ℝ) (y : ℝ) :
    quarantinedProfile p k₁ 0 y = exp (-((p.γ₁ + p.γ₂) * y)) *
      ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
        ∫ a in 0..z, k₁ a * exp ((p.μ₁ + p.q₁) * a) := by
  rw [quarantinedProfile, cohort_eq_exp_mul]
  congr 1
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [exposedProfile_zero]
  rw [show (p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z = -((p.μ₁ + p.q₁) * z) + (p.γ₁ + p.γ₂) * z by ring,
    exp_add]
  ring

-- The integrand of `F(0)` is the sum of those of `𝓡₁` and `𝓡₂`.
private theorem integrand_reproductionFunctional_zero (p : Rates) (U k₁ k₂ : ℝ → ℝ)
    (hk₁ : Continuous k₁) (b : ℝ) :
    k₂ b * U b * infectiousProfile p k₁ 0 b =
      k₂ b * U b * exp (-(p.γ * b)) *
          (∫ σ in 0..b, p.μ₁ * exp ((p.γ - p.μ₁ - p.q₁) * σ) *
            ∫ y in 0..σ, k₁ y * exp ((p.μ₁ + p.q₁) * y)) +
        k₂ b * U b * exp (-(p.γ * b)) *
          ∫ y in 0..b, p.γ₁ * exp ((p.γ - p.γ₁ - p.γ₂) * y) *
            ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
              ∫ a in 0..z, k₁ a * exp ((p.μ₁ + p.q₁) * a) := by
  have h1 : Continuous fun σ => p.μ₁ * exposedProfile p k₁ 0 σ * exp (p.γ * σ) :=
    (continuous_const.mul (continuous_exposedProfile hk₁ 0)).mul (by fun_prop)
  have h2 : Continuous fun σ => p.γ₁ * quarantinedProfile p k₁ 0 σ * exp (p.γ * σ) :=
    (continuous_const.mul (continuous_quarantinedProfile hk₁ 0)).mul (by fun_prop)
  have hsplit : ∫ σ in 0..b, (p.μ₁ * exposedProfile p k₁ 0 σ +
      p.γ₁ * quarantinedProfile p k₁ 0 σ) * exp (p.γ * σ) =
      (∫ σ in 0..b, p.μ₁ * exp ((p.γ - p.μ₁ - p.q₁) * σ) *
          ∫ y in 0..σ, k₁ y * exp ((p.μ₁ + p.q₁) * y)) +
        ∫ y in 0..b, p.γ₁ * exp ((p.γ - p.γ₁ - p.γ₂) * y) *
          ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
            ∫ a in 0..z, k₁ a * exp ((p.μ₁ + p.q₁) * a) := by
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun σ _ => ?_
      simp only [exposedProfile_zero, quarantinedProfile_zero]
      rw [show (p.γ - p.μ₁ - p.q₁) * σ = -((p.μ₁ + p.q₁) * σ) + p.γ * σ by ring,
        show (p.γ - p.γ₁ - p.γ₂) * σ = -((p.γ₁ + p.γ₂) * σ) + p.γ * σ by ring, exp_add,
        exp_add]
      ring
    · refine (h1.congr fun σ => ?_).intervalIntegrable _ _
      simp only [exposedProfile_zero]
      rw [show (p.γ - p.μ₁ - p.q₁) * σ = -((p.μ₁ + p.q₁) * σ) + p.γ * σ by ring, exp_add]
      ring
    · refine (h2.congr fun σ => ?_).intervalIntegrable _ _
      simp only [quarantinedProfile_zero]
      rw [show (p.γ - p.γ₁ - p.γ₂) * σ = -((p.γ₁ + p.γ₂) * σ) + p.γ * σ by ring, exp_add]
      ring
  rw [infectiousProfile, cohort_eq_exp_mul, hsplit]
  ring

-- **The basic reproduction number as the sum of two routes** (Kumar and Abbas 2020,
-- Eqs. (3.11), (3.26) and (3.27)). For continuous `k₁`, if the integrands of `𝓡₁` and `𝓡₂` are
-- integrable on `(0, ∞)`, then `F(0) = 𝓡₁ + 𝓡₂`.
theorem reproductionFunctional_zero (hk₁ : Continuous k₁)
    (h₁ : IntegrableOn (fun b => k₂ b * U b * exp (-(p.γ * b)) *
      ∫ σ in 0..b, p.μ₁ * exp ((p.γ - p.μ₁ - p.q₁) * σ) *
        ∫ y in 0..σ, k₁ y * exp ((p.μ₁ + p.q₁) * y)) (Ioi 0))
    (h₂ : IntegrableOn (fun x => k₂ x * U x * exp (-(p.γ * x)) *
      ∫ y in 0..x, p.γ₁ * exp ((p.γ - p.γ₁ - p.γ₂) * y) *
        ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
          ∫ a in 0..z, k₁ a * exp ((p.μ₁ + p.q₁) * a)) (Ioi 0)) :
    reproductionFunctional p U k₁ k₂ 0 =
      directReproduction p U k₁ k₂ + quarantineReproduction p U k₁ k₂ := by
  rw [reproductionFunctional, directReproduction, quarantineReproduction,
    ← integral_add h₁ h₂]
  exact integral_congr_ae (Eventually.of_forall fun b =>
    integrand_reproductionFunctional_zero p U k₁ k₂ hk₁ b)

/-! ### Backward (adjoint) weights -/

section Backward

variable {g : ℝ → ℝ} {c : ℝ}

-- `g e^{-c z}` is integrable on `(0, ∞)` when `g` is and `c ≥ 0`.
private theorem integrableOn_mul_exp_neg (hgi : IntegrableOn g (Ioi 0)) (hc : 0 ≤ c) :
    IntegrableOn (fun z => g z * exp (-(c * z))) (Ioi 0) := by
  refine hgi.norm.mono' (hgi.aestronglyMeasurable.mul (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_)
  rw [norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
  have : exp (-(c * z)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hz])
  calc ‖g z‖ * exp (-(c * z)) ≤ ‖g z‖ * 1 := by gcongr
    _ = ‖g z‖ := mul_one _

-- `∫_{(a, ∞)} g(z) e^{c (a - z)} dz = e^{c a} (∫_{(0, ∞)} g e^{-c ·} - ∫₀ᵃ g e^{-c ·})`
-- for `a ≥ 0`.
private theorem backward_eq (hgi : IntegrableOn g (Ioi 0)) (hc : 0 ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    ∫ z in Ioi a, g z * exp (c * (a - z)) = exp (c * a) *
      ((∫ z in Ioi 0, g z * exp (-(c * z))) - ∫ z in 0..a, g z * exp (-(c * z))) := by
  have hG := integrableOn_mul_exp_neg hgi hc
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hG ha, sub_sub_cancel, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [show c * (a - z) = c * a + -(c * z) by ring, exp_add]
  ring

private theorem hasDerivAt_backward (hgc : ContinuousOn g (Ici 0)) (hgi : IntegrableOn g (Ioi 0))
    (hc : 0 ≤ c) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun a => ∫ z in Ioi a, g z * exp (c * (a - z)))
      (c * (∫ z in Ioi a, g z * exp (c * (a - z))) - g a) a := by
  set C := ∫ z in Ioi 0, g z * exp (-(c * z))
  have hGc : ContinuousOn (fun z => g z * exp (-(c * z))) (Ici 0) :=
    hgc.mul (by fun_prop)
  have hFTC : HasDerivAt (fun a => ∫ z in 0..a, g z * exp (-(c * z))) (g a * exp (-(c * a))) a :=
    intervalIntegral.integral_hasDerivAt_right
      ((hGc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ha.le)
      ((hGc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi a ha)
      (hGc.continuousAt (Ici_mem_nhds ha))
  have hE : HasDerivAt (fun a => exp (c * a)) (exp (c * a) * c) a := by
    simpa using ((hasDerivAt_id a).const_mul c).exp
  have h := hE.mul (hFTC.const_sub C)
  have hev : (fun a => ∫ z in Ioi a, g z * exp (c * (a - z))) =ᶠ[𝓝 a]
      fun a => exp (c * a) * (C - ∫ z in 0..a, g z * exp (-(c * z))) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha) fun b hb => backward_eq hgi hc (le_of_lt hb)
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [backward_eq hgi hc ha.le]
  have : exp (c * a) * exp (-(c * a)) = 1 := by rw [← exp_add]; simp
  linear_combination (-(g a)) * this

private theorem continuousOn_backward (hgc : ContinuousOn g (Ici 0)) (hgi : IntegrableOn g (Ioi 0))
    (hc : 0 ≤ c) : ContinuousOn (fun a => ∫ z in Ioi a, g z * exp (c * (a - z))) (Ici 0) := by
  intro a ha
  rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha
  · have hGc : ContinuousOn (fun z => g z * exp (-(c * z))) (Ici 0) := hgc.mul (by fun_prop)
    have hprim : ContinuousOn (fun b => ∫ z in 0..b, g z * exp (-(c * z))) (Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        ((hGc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one)
        (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
      rwa [uIcc_of_le zero_le_one] at this
    have hR : ContinuousWithinAt (fun b => exp (c * b) *
        ((∫ z in Ioi 0, g z * exp (-(c * z))) - ∫ z in 0..b, g z * exp (-(c * z)))) (Ici 0) 0 := by
      have h1 : ContinuousWithinAt (fun b => ∫ z in 0..b, g z * exp (-(c * z))) (Ici 0) 0 :=
        (hprim 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE zero_lt_one)
      exact (Continuous.continuousWithinAt (by fun_prop)).mul (continuousWithinAt_const.sub h1)
    exact hR.congr (fun b hb => backward_eq hgi hc hb) (backward_eq hgi hc le_rfl)
  · exact (hasDerivAt_backward hgc hgi hc ha).continuousAt.continuousWithinAt

private theorem backward_nonneg (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ ∫ z in Ioi a, g z * exp (c * (a - z)) :=
  setIntegral_nonneg measurableSet_Ioi fun z hz =>
    mul_nonneg (hg0 z (ha.trans (le_of_lt hz))) (exp_pos _).le

private theorem backward_le (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z) (hgi : IntegrableOn g (Ioi 0)) (hc : 0 ≤ c)
    {a : ℝ} (ha : 0 ≤ a) : ∫ z in Ioi a, g z * exp (c * (a - z)) ≤ ∫ z in Ioi a, g z := by
  have hga : IntegrableOn g (Ioi a) := hgi.mono_set (Ioi_subset_Ioi ha)
  have hGa : IntegrableOn (fun z => g z * exp (c * (a - z))) (Ioi a) := by
    have := (integrableOn_mul_exp_neg hgi hc).mono_set (Ioi_subset_Ioi ha)
    refine IntegrableOn.congr_fun (this.const_mul (exp (c * a))) (fun z _ => ?_) measurableSet_Ioi
    rw [show c * (a - z) = c * a + -(c * z) by ring, exp_add]
    ring
  refine setIntegral_mono_on hGa hga measurableSet_Ioi fun z hz => ?_
  have h1 : exp (c * (a - z)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hz])
  calc g z * exp (c * (a - z)) ≤ g z * 1 := by
        gcongr
        exact hg0 z (ha.trans (le_of_lt hz))
    _ = g z := mul_one _

private theorem tendsto_backward (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z) (hgi : IntegrableOn g (Ioi 0))
    (hc : 0 ≤ c) : Tendsto (fun a => ∫ z in Ioi a, g z * exp (c * (a - z))) atTop (𝓝 0) := by
  have hT : Tendsto (fun a => ∫ z in Ioi a, g z) atTop (𝓝 0) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id
    have h' := h.const_sub (∫ z in Ioi 0, g z)
    rw [sub_self] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with a ha
    exact (intervalIntegral.integral_Ioi_sub_Ioi hgi ha ▸ (sub_sub_cancel _ _)).symm ▸ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with a ha using backward_nonneg hg0 ha
  · filter_upwards [eventually_ge_atTop 0] with a ha using backward_le hg0 hgi hc ha

private theorem integrableOn_backward (hgc : ContinuousOn g (Ici 0)) (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z)
    (hgi : IntegrableOn g (Ioi 0)) (hc : 0 < c) :
    IntegrableOn (fun a => ∫ z in Ioi a, g z * exp (c * (a - z))) (Ioi 0) := by
  set W := fun a => ∫ z in Ioi a, g z * exp (c * (a - z)) with hW
  have hWc := continuousOn_backward hgc hgi hc.le
  have hgI : 0 ≤ ∫ z in Ioi 0, g z := setIntegral_nonneg measurableSet_Ioi fun z hz =>
    hg0 z (le_of_lt hz)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * (∫ z in Ioi 0, g z) / c) 0
    (fun A => ?_) tendsto_id ?_
  · rcases le_total 0 A with hA | hA
    · exact (hWc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · simp [Ioc_eq_empty_of_le hA]
  filter_upwards [eventually_ge_atTop 0] with A hA
  have hFTC : ∫ a in 0..A, (c * W a - g a) = W A - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hA (hWc.mono Icc_subset_Ici_self)
      (fun a ha => hasDerivAt_backward hgc hgi hc.le ha.1)
      ((((hWc.mono Icc_subset_Ici_self).const_smul c).sub
        (hgc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hA)
  have hWi : IntervalIntegrable W volume 0 A :=
    (hWc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hA
  have hgi' : IntervalIntegrable g volume 0 A :=
    (hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hA
  rw [intervalIntegral.integral_sub (hWi.const_mul c) hgi', intervalIntegral.integral_const_mul]
    at hFTC
  have hnorm : ∫ a in 0..A, ‖W a‖ = ∫ a in 0..A, W a :=
    intervalIntegral.integral_congr fun a ha => by
      rw [uIcc_of_le hA] at ha
      exact Real.norm_of_nonneg (backward_nonneg hg0 ha.1)
  have hW0 : 0 ≤ W 0 := backward_nonneg hg0 le_rfl
  have hWA : W A ≤ ∫ z in Ioi 0, g z :=
    (backward_le hg0 hgi hc.le hA).trans (setIntegral_mono_set hgi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hg0 z (le_of_lt hz)))
      (Eventually.of_forall (Ioi_subset_Ioi hA)))
  have hgA : ∫ a in 0..A, g a ≤ ∫ z in Ioi 0, g z := by
    rw [intervalIntegral.integral_of_le hA]
    exact setIntegral_mono_set hgi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hg0 z (le_of_lt hz)))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  change ∫ x in 0..A, ‖W x‖ ≤ _
  rw [hnorm, le_div_iff₀ hc]
  nlinarith

-- `g e^{c (a - z)}` integrates to `0` against `g = 0`.
private theorem backward_of_eq_zero (c a : ℝ) (hg : ∀ z, g z = 0) :
    ∫ z in Ioi a, g z * exp (c * (a - z)) = 0 := by
  simp [hg]

-- Integrability of a backward weight when `c > 0`, or when `g = 0` as soon as `c = 0`.
private theorem integrableOn_backward' (hgc : ContinuousOn g (Ici 0))
    (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z) (hgi : IntegrableOn g (Ioi 0)) (hc : 0 ≤ c)
    (hzero : c = 0 → ∀ z, g z = 0) :
    IntegrableOn (fun a => ∫ z in Ioi a, g z * exp (c * (a - z))) (Ioi 0) := by
  rcases hc.eq_or_lt with h | h
  · simp only [backward_of_eq_zero c _ (hzero h.symm)]
    exact integrableOn_zero
  · exact integrableOn_backward hgc hg0 hgi h

end Backward

/-! ### Duality between forward profiles and backward weights -/

section Duality

variable {f g : ℝ → ℝ} {c : ℝ}

-- Tonelli on the triangle `0 < y ≤ z`: `∫ g · (forward profile of f)` equals
-- `∫ f · (backward weight of g)`, as extended nonnegative integrals.
private theorem lintegral_mul_cohort_eq (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z)
    (hG : IntegrableOn (fun z => g z * exp (-(c * z))) (Ioi 0)) :
    ∫⁻ z in Ioi 0, ENNReal.ofReal (g z * ∫ y in 0..z, f y * exp (c * (y - z))) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (f y * ∫ z in Ioi y, g z * exp (c * (y - z))) := by
  let F : ℝ → ℝ → ℝ := fun z y => g z * (f y * exp (c * (y - z)))
  have hFc : Continuous (Function.uncurry F) := by
    simp only [F]
    fun_prop
  let K : ℝ → ℝ → ENNReal := fun z y => if y ≤ z then ENNReal.ofReal (F z y) else 0
  have hK : Measurable (Function.uncurry K) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp hFc.measurable
  have hF0 : ∀ z y, 0 < y → y ≤ z → 0 ≤ F z y := fun z y hy hyz =>
    mul_nonneg (hg0 z (hy.le.trans hyz)) (mul_nonneg (hf0 y hy.le) (exp_pos _).le)
  -- The inner integral in `y`.
  have hL : ∀ z ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (g z * ∫ y in 0..z, f y * exp (c * (y - z))) = ∫⁻ y in Ioi 0, K z y := by
    intro z hz
    have hKz : (fun y => K z y) = (Iic z).indicator fun y => ENNReal.ofReal (F z y) := by
      funext y
      simp only [K, indicator, mem_Iic]
    rw [hKz, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le (le_of_lt hz), ← intervalIntegral.integral_const_mul]
    · exact (hFc.comp (Continuous.prodMk_right z)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy =>
        hF0 z y hy.1 hy.2)
  -- The inner integral in `z`.
  have hR : ∀ y ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (f y * ∫ z in Ioi y, g z * exp (c * (y - z))) = ∫⁻ z in Ioi 0, K z y := by
    intro y hy
    have hKy : (fun z => K z y) = (Ici y).indicator fun z => ENNReal.ofReal (F z y) := by
      funext z
      simp only [K, indicator, mem_Ici]
    rw [hKy, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.2 (Ici_subset_Ioi.2 hy), setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      simp only [F]
      ring
    · have := (hG.mono_set (Ioi_subset_Ioi (le_of_lt hy))).const_mul (f y * exp (c * y))
      refine IntegrableOn.congr_fun this (fun z _ => ?_) measurableSet_Ioi
      simp only [F]
      rw [show c * (y - z) = c * y + -(c * z) by ring, exp_add]
      ring
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hF0 z y hy (le_of_lt hz))
  rw [setLIntegral_congr_fun measurableSet_Ioi hL, setLIntegral_congr_fun measurableSet_Ioi hR]
  exact lintegral_lintegral_swap hK.aemeasurable

-- Real-valued form of `lintegral_mul_cohort_eq`: the two integrands are integrable together, and
-- then have the same integral.
private theorem integral_mul_cohort_eq (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) (hg0 : ∀ z, 0 ≤ z → 0 ≤ g z) (hgi : IntegrableOn g (Ioi 0))
    (hc : 0 ≤ c) :
    (IntegrableOn (fun z => g z * ∫ y in 0..z, f y * exp (c * (y - z))) (Ioi 0) ↔
      IntegrableOn (fun y => f y * ∫ z in Ioi y, g z * exp (c * (y - z))) (Ioi 0)) ∧
    ∫ z in Ioi 0, g z * (∫ y in 0..z, f y * exp (c * (y - z))) =
      ∫ y in Ioi 0, f y * ∫ z in Ioi y, g z * exp (c * (y - z)) := by
  have h := lintegral_mul_cohort_eq (c := c) hf hg hf0 hg0 (integrableOn_mul_exp_neg hgi hc)
  have hm₁ : AEStronglyMeasurable (fun z => g z * ∫ y in 0..z, f y * exp (c * (y - z)))
      (volume.restrict (Ioi 0)) :=
    (hg.mul (continuous_cohort hf c)).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun y => f y * ∫ z in Ioi y, g z * exp (c * (y - z)))
      (volume.restrict (Ioi 0)) :=
    ((hf.continuousOn.mul (continuousOn_backward hg.continuousOn hgi hc)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hn₁ : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun z => g z * ∫ y in 0..z, f y * exp (c * (y - z)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
      mul_nonneg (hg0 z (le_of_lt hz)) (intervalIntegral.integral_nonneg (le_of_lt hz)
        fun y hy => mul_nonneg (hf0 y hy.1) (exp_pos _).le))
  have hn₂ : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun y => f y * ∫ z in Ioi y, g z * exp (c * (y - z)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy =>
      mul_nonneg (hf0 y (le_of_lt hy)) (backward_nonneg hg0 (le_of_lt hy)))
  refine ⟨?_, ?_⟩
  · simp only [IntegrableOn, Integrable, hm₁, hm₂, true_and, hasFiniteIntegral_iff_ofReal hn₁,
      hasFiniteIntegral_iff_ofReal hn₂, h]
  · rw [integral_eq_lintegral_of_nonneg_ae hn₁ hm₁, integral_eq_lintegral_of_nonneg_ae hn₂ hm₂, h]

end Duality

/-! ### The Lyapunov functional -/

-- The weight `α₃(a) = ∫_a^∞ k₂(x) U(x) e^{γ (a - x)} dx` of the infectious fraction in the
-- Lyapunov functional (Kumar and Abbas 2020, Eq. (3.21)): it solves `α₃' - γ α₃ = -k₂ U` at ages
-- `a > 0` (`hasDerivAt_lyapunovWeight₃`).
noncomputable def lyapunovWeight₃ (p : Rates) (U k₂ : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in Ioi a, k₂ x * U x * exp (p.γ * (a - x))

-- The weight `α₂(a) = ∫_a^∞ γ₁ α₃(z) e^{(γ₁ + γ₂)(a - z)} dz` of the quarantined fraction in the
-- Lyapunov functional (Kumar and Abbas 2020, Eq. (3.18)), with `α₃ = lyapunovWeight₃ p U k₂`.
noncomputable def lyapunovWeight₂ (p : Rates) (U k₂ : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ z in Ioi a, p.γ₁ * lyapunovWeight₃ p U k₂ z * exp ((p.γ₁ + p.γ₂) * (a - z))

-- The weight `α₁(a) = ∫_a^∞ (q₁ α₂(z) + μ₁ α₃(z)) e^{(μ₁ + q₁)(a - z)} dz` of the exposed fraction
-- in the Lyapunov functional (Kumar and Abbas 2020, Eq. (3.17)), with `α₂ = lyapunovWeight₂ p U k₂`
-- and `α₃ = lyapunovWeight₃ p U k₂`.
noncomputable def lyapunovWeight₁ (p : Rates) (U k₂ : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ z in Ioi a, (p.q₁ * lyapunovWeight₂ p U k₂ z + p.μ₁ * lyapunovWeight₃ p U k₂ z) *
    exp ((p.μ₁ + p.q₁) * (a - z))

/-- **Lyapunov functional of the age-structured SEQIR model.**
`V(t) = ∫₀^∞ [α₁(a) e(a, t) + α₂(a) q(a, t) + α₃(a) i(a, t)] da` (Kumar and Abbas 2020,
Eq. (3.12)), with the weights `lyapunovWeight₁`, `lyapunovWeight₂` and `lyapunovWeight₃`;
`e a t`, `q a t` and `i a t` are the fractions at age `a` and time `t`. -/
noncomputable def lyapunovFunctional (p : Rates) (U k₂ : ℝ → ℝ) (e q i : ℝ → ℝ → ℝ) (t : ℝ) :
    ℝ :=
  ∫ a in Ioi 0, (lyapunovWeight₁ p U k₂ a * e a t + lyapunovWeight₂ p U k₂ a * q a t +
    lyapunovWeight₃ p U k₂ a * i a t)

/-- **Solutions of the age-structured SEQIR model** (Kumar and Abbas 2020, Eq. (2.3)): the
fractions `s a t`, `e a t`, `q a t`, `i a t` of susceptible, exposed, quarantined and infectious
individuals at age `a` and time `t`. For `t > 0` they equal `1, 0, 0, 0` at age `0` and are
continuous at age `0` from the right; at all `a > 0` and `t > 0` they are differentiable in `a`
and in `t`, and along cohorts `(∂_t + ∂_a) s = -φ s`, `(∂_t + ∂_a) e = φ s - (μ₁ + q₁) e`,
`(∂_t + ∂_a) q = q₁ e - (γ₁ + γ₂) q` and `(∂_t + ∂_a) i = μ₁ e + γ₁ q - γ i`, where
`φ(a, t) = forceOfInfection U k₁ k₂ (i · t) a = ∫₀^∞ k₁(a) k₂(σ) U(σ) i(σ, t) dσ`. The recovered
fraction is `r = 1 - s - e - q - i`. -/
structure IsSolution (p : Rates) (U k₁ k₂ : ℝ → ℝ) (s e q i : ℝ → ℝ → ℝ) : Prop where
  s_zero : ∀ t, 0 < t → s 0 t = 1
  e_zero : ∀ t, 0 < t → e 0 t = 0
  q_zero : ∀ t, 0 < t → q 0 t = 0
  i_zero : ∀ t, 0 < t → i 0 t = 0
  continuousWithinAt_s : ∀ t, 0 < t → ContinuousWithinAt (fun a => s a t) (Ici 0) 0
  continuousWithinAt_e : ∀ t, 0 < t → ContinuousWithinAt (fun a => e a t) (Ici 0) 0
  continuousWithinAt_q : ∀ t, 0 < t → ContinuousWithinAt (fun a => q a t) (Ici 0) 0
  continuousWithinAt_i : ∀ t, 0 < t → ContinuousWithinAt (fun a => i a t) (Ici 0) 0
  differentiableAt_age : ∀ a t, 0 < a → 0 < t →
    DifferentiableAt ℝ (fun a => s a t) a ∧ DifferentiableAt ℝ (fun a => e a t) a ∧
      DifferentiableAt ℝ (fun a => q a t) a ∧ DifferentiableAt ℝ (fun a => i a t) a
  differentiableAt_time : ∀ a t, 0 < a → 0 < t →
    DifferentiableAt ℝ (s a) t ∧ DifferentiableAt ℝ (e a) t ∧ DifferentiableAt ℝ (q a) t ∧
      DifferentiableAt ℝ (i a) t
  pde_s : ∀ a t, 0 < a → 0 < t → deriv (s a) t + deriv (fun a => s a t) a =
    -(forceOfInfection U k₁ k₂ (fun σ => i σ t) a * s a t)
  pde_e : ∀ a t, 0 < a → 0 < t → deriv (e a) t + deriv (fun a => e a t) a =
    forceOfInfection U k₁ k₂ (fun σ => i σ t) a * s a t - (p.μ₁ + p.q₁) * e a t
  pde_q : ∀ a t, 0 < a → 0 < t → deriv (q a) t + deriv (fun a => q a t) a =
    p.q₁ * e a t - (p.γ₁ + p.γ₂) * q a t
  pde_i : ∀ a t, 0 < a → 0 < t → deriv (i a) t + deriv (fun a => i a t) a =
    p.μ₁ * e a t + p.γ₁ * q a t - p.γ * i a t

section Weights

variable (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁) (hγ₁ : 0 ≤ p.γ₁) (hγ₂ : 0 ≤ p.γ₂) (hγ : 0 ≤ p.γ)
  (hk₂ : Continuous k₂) (hU : Continuous U) (hk₂0 : ∀ a, 0 ≤ a → 0 ≤ k₂ a)
  (hU0 : ∀ a, 0 ≤ a → 0 ≤ U a) (hk₂U : IntegrableOn (fun x => k₂ x * U x) (Ioi 0))
include hγ hk₂ hU hk₂0 hU0 hk₂U

omit hk₂0 hU0 in
theorem continuousOn_lyapunovWeight₃ : ContinuousOn (lyapunovWeight₃ p U k₂) (Ici 0) :=
  continuousOn_backward (g := fun x => k₂ x * U x) (hk₂.mul hU).continuousOn hk₂U hγ

omit hk₂0 hU0 in
theorem hasDerivAt_lyapunovWeight₃ {a : ℝ} (ha : 0 < a) :
    HasDerivAt (lyapunovWeight₃ p U k₂) (p.γ * lyapunovWeight₃ p U k₂ a - k₂ a * U a) a :=
  hasDerivAt_backward (g := fun x => k₂ x * U x) (hk₂.mul hU).continuousOn hk₂U hγ ha

omit hk₂ hU hk₂U hγ in
theorem lyapunovWeight₃_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ lyapunovWeight₃ p U k₂ a :=
  backward_nonneg (g := fun x => k₂ x * U x) (fun z hz => mul_nonneg (hk₂0 z hz) (hU0 z hz)) ha

omit hk₂ hU in
theorem tendsto_lyapunovWeight₃ : Tendsto (lyapunovWeight₃ p U k₂) atTop (𝓝 0) :=
  tendsto_backward (g := fun x => k₂ x * U x) (fun z hz => mul_nonneg (hk₂0 z hz) (hU0 z hz))
    hk₂U hγ

variable (hα₃ : IntegrableOn (lyapunovWeight₃ p U k₂) (Ioi 0))
include hγ₁ hγ₂ hα₃

omit hk₂0 hU0 in
theorem continuousOn_lyapunovWeight₂ : ContinuousOn (lyapunovWeight₂ p U k₂) (Ici 0) :=
  continuousOn_backward (g := fun z => p.γ₁ * lyapunovWeight₃ p U k₂ z)
    (continuousOn_const.mul (continuousOn_lyapunovWeight₃ hγ hk₂ hU hk₂U)) (hα₃.const_mul _)
    (add_nonneg hγ₁ hγ₂)

omit hk₂0 hU0 in
theorem hasDerivAt_lyapunovWeight₂ {a : ℝ} (ha : 0 < a) :
    HasDerivAt (lyapunovWeight₂ p U k₂)
      ((p.γ₁ + p.γ₂) * lyapunovWeight₂ p U k₂ a - p.γ₁ * lyapunovWeight₃ p U k₂ a) a :=
  hasDerivAt_backward (g := fun z => p.γ₁ * lyapunovWeight₃ p U k₂ z)
    (continuousOn_const.mul (continuousOn_lyapunovWeight₃ hγ hk₂ hU hk₂U)) (hα₃.const_mul _)
    (add_nonneg hγ₁ hγ₂) ha

omit hk₂ hU hk₂U hγ hγ₂ hα₃ in
theorem lyapunovWeight₂_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ lyapunovWeight₂ p U k₂ a :=
  backward_nonneg (g := fun z => p.γ₁ * lyapunovWeight₃ p U k₂ z)
    (fun _ hz => mul_nonneg hγ₁ (lyapunovWeight₃_nonneg hk₂0 hU0 hz)) ha

omit hk₂ hU hγ hk₂U in
theorem tendsto_lyapunovWeight₂ : Tendsto (lyapunovWeight₂ p U k₂) atTop (𝓝 0) :=
  tendsto_backward (g := fun z => p.γ₁ * lyapunovWeight₃ p U k₂ z)
    (fun _ hz => mul_nonneg hγ₁ (lyapunovWeight₃_nonneg hk₂0 hU0 hz)) (hα₃.const_mul _)
    (add_nonneg hγ₁ hγ₂)

theorem integrableOn_lyapunovWeight₂ : IntegrableOn (lyapunovWeight₂ p U k₂) (Ioi 0) :=
  integrableOn_backward' (g := fun z => p.γ₁ * lyapunovWeight₃ p U k₂ z)
    (continuousOn_const.mul (continuousOn_lyapunovWeight₃ hγ hk₂ hU hk₂U))
    (fun z hz => mul_nonneg hγ₁ (lyapunovWeight₃_nonneg hk₂0 hU0 hz)) (hα₃.const_mul _)
    (add_nonneg hγ₁ hγ₂) fun h _ => by
      have : p.γ₁ = 0 := by linarith
      simp [this]

-- The source term of `α₁`.
private theorem integrableOn_lyapunovSource₁ :
    IntegrableOn (fun z => p.q₁ * lyapunovWeight₂ p U k₂ z + p.μ₁ * lyapunovWeight₃ p U k₂ z)
      (Ioi 0) :=
  ((integrableOn_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃).const_mul _).add
    (hα₃.const_mul _)

omit hk₂0 hU0 in
private theorem continuousOn_lyapunovSource₁ :
    ContinuousOn (fun z => p.q₁ * lyapunovWeight₂ p U k₂ z + p.μ₁ * lyapunovWeight₃ p U k₂ z)
      (Ici 0) :=
  (continuousOn_const.mul (continuousOn_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃)).add
    (continuousOn_const.mul (continuousOn_lyapunovWeight₃ hγ hk₂ hU hk₂U))

include hμ₁ hq₁

omit hk₂ hU hk₂U hγ hγ₂ hα₃ in
private theorem lyapunovSource₁_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ p.q₁ * lyapunovWeight₂ p U k₂ z + p.μ₁ * lyapunovWeight₃ p U k₂ z :=
  add_nonneg (mul_nonneg hq₁ (lyapunovWeight₂_nonneg hγ₁ hk₂0 hU0 hz))
    (mul_nonneg hμ₁ (lyapunovWeight₃_nonneg hk₂0 hU0 hz))

theorem continuousOn_lyapunovWeight₁ : ContinuousOn (lyapunovWeight₁ p U k₂) (Ici 0) :=
  continuousOn_backward (continuousOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃)
    (integrableOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃)
    (add_nonneg hμ₁ hq₁)

theorem hasDerivAt_lyapunovWeight₁ {a : ℝ} (ha : 0 < a) :
    HasDerivAt (lyapunovWeight₁ p U k₂)
      ((p.μ₁ + p.q₁) * lyapunovWeight₁ p U k₂ a -
        (p.q₁ * lyapunovWeight₂ p U k₂ a + p.μ₁ * lyapunovWeight₃ p U k₂ a)) a :=
  hasDerivAt_backward (continuousOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃)
    (integrableOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃)
    (add_nonneg hμ₁ hq₁) ha

omit hk₂ hU hk₂U hγ hγ₂ hα₃ in
theorem lyapunovWeight₁_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ lyapunovWeight₁ p U k₂ a :=
  backward_nonneg (fun _ hz => lyapunovSource₁_nonneg hμ₁ hq₁ hγ₁ hk₂0 hU0 hz) ha

theorem tendsto_lyapunovWeight₁ : Tendsto (lyapunovWeight₁ p U k₂) atTop (𝓝 0) :=
  tendsto_backward (fun _ hz => lyapunovSource₁_nonneg hμ₁ hq₁ hγ₁ hk₂0 hU0 hz)
    (integrableOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃)
    (add_nonneg hμ₁ hq₁)

theorem integrableOn_lyapunovWeight₁ : IntegrableOn (lyapunovWeight₁ p U k₂) (Ioi 0) :=
  integrableOn_backward' (continuousOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃)
    (fun z hz => lyapunovSource₁_nonneg hμ₁ hq₁ hγ₁ hk₂0 hU0 hz)
    (integrableOn_lyapunovSource₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃)
    (add_nonneg hμ₁ hq₁) fun h _ => by
      have h1 : p.μ₁ = 0 := by linarith
      have h2 : p.q₁ = 0 := by linarith
      simp [h1, h2]

-- **Duality for the reproduction number** (Kumar and Abbas 2020, Eqs. (3.23)–(3.29), after
-- exchanging the order of integration): `∫₀^∞ k₁ α₁ = F(0)`, and `k₁ α₁` is integrable.
theorem integral_mul_lyapunovWeight₁ (hk₁ : Continuous k₁) (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a)
    (hR₀ : IntegrableOn (fun b => k₂ b * U b * infectiousProfile p k₁ 0 b) (Ioi 0)) :
    IntegrableOn (fun a => k₁ a * lyapunovWeight₁ p U k₂ a) (Ioi 0) ∧
      ∫ a in Ioi 0, k₁ a * lyapunovWeight₁ p U k₂ a = reproductionFunctional p U k₁ k₂ 0 := by
  have hα₃c := continuousOn_lyapunovWeight₃ hγ hk₂ hU hk₂U
  have hα₂c := continuousOn_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃
  have hα₂i := integrableOn_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃
  have hêc := continuous_exposedProfile (p := p) hk₁ 0
  have hqhc := continuous_quarantinedProfile (p := p) hk₁ 0
  have hê0 : ∀ y, 0 ≤ y → 0 ≤ exposedProfile p k₁ 0 y := fun y hy =>
    exposedProfile_nonneg hk₁0 0 hy
  have hqh0 : ∀ y, 0 ≤ y → 0 ≤ quarantinedProfile p k₁ 0 y := fun y hy =>
    quarantinedProfile_nonneg hq₁ hk₁0 0 hy
  have hα₃0 : ∀ y, 0 ≤ y → 0 ≤ lyapunovWeight₃ p U k₂ y := fun y hy =>
    lyapunovWeight₃_nonneg hk₂0 hU0 hy
  have hα₂0 : ∀ y, 0 ≤ y → 0 ≤ lyapunovWeight₂ p U k₂ y := fun y hy =>
    lyapunovWeight₂_nonneg hγ₁ hk₂0 hU0 hy
  have hmax : Continuous fun z : ℝ => max z 0 := continuous_id.max continuous_const
  have hmax0 : ∀ z : ℝ, max z 0 ∈ Ici (0 : ℝ) := fun z => le_max_right z 0
  -- Step 1: `F(0) = ∫ (μ₁ ê₀ + γ₁ q̂₀) α₃`.
  have D1 := integral_mul_cohort_eq (c := p.γ)
    (f := fun σ => p.μ₁ * exposedProfile p k₁ 0 σ + p.γ₁ * quarantinedProfile p k₁ 0 σ)
    (g := fun x => k₂ x * U x) ((continuous_const.mul hêc).add (continuous_const.mul hqhc))
    (hk₂.mul hU) (fun y hy => add_nonneg (mul_nonneg hμ₁ (hê0 y hy))
      (mul_nonneg hγ₁ (hqh0 y hy))) (fun z hz => mul_nonneg (hk₂0 z hz) (hU0 z hz)) hk₂U hγ
  have h1int : IntegrableOn (fun y => (p.μ₁ * exposedProfile p k₁ 0 y +
      p.γ₁ * quarantinedProfile p k₁ 0 y) * lyapunovWeight₃ p U k₂ y) (Ioi 0) := D1.1.1 hR₀
  have h1eq : reproductionFunctional p U k₁ k₂ 0 = ∫ y in Ioi 0, (p.μ₁ * exposedProfile p k₁ 0 y +
      p.γ₁ * quarantinedProfile p k₁ 0 y) * lyapunovWeight₃ p U k₂ y := D1.2
  -- The two routes separately.
  have hA : IntegrableOn (fun y => p.μ₁ * exposedProfile p k₁ 0 y * lyapunovWeight₃ p U k₂ y)
      (Ioi 0) := by
    refine h1int.mono' ((((continuous_const.mul hêc).continuousOn.mul hα₃c).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have h1 := mul_nonneg (mul_nonneg hμ₁ (hê0 y (le_of_lt hy))) (hα₃0 y (le_of_lt hy))
    have h2 := mul_nonneg (mul_nonneg hγ₁ (hqh0 y (le_of_lt hy))) (hα₃0 y (le_of_lt hy))
    rw [Real.norm_of_nonneg h1]
    nlinarith
  have hB : IntegrableOn (fun y => p.γ₁ * quarantinedProfile p k₁ 0 y * lyapunovWeight₃ p U k₂ y)
      (Ioi 0) := by
    refine h1int.mono' ((((continuous_const.mul hqhc).continuousOn.mul hα₃c).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have h1 := mul_nonneg (mul_nonneg hμ₁ (hê0 y (le_of_lt hy))) (hα₃0 y (le_of_lt hy))
    have h2 := mul_nonneg (mul_nonneg hγ₁ (hqh0 y (le_of_lt hy))) (hα₃0 y (le_of_lt hy))
    rw [Real.norm_of_nonneg h2]
    nlinarith
  -- Step 2: `∫ γ₁ α₃ q̂₀ = ∫ q₁ ê₀ α₂`.
  have hg₂c : Continuous fun z => p.γ₁ * lyapunovWeight₃ p U k₂ (max z 0) :=
    continuous_const.mul (hα₃c.comp_continuous hmax hmax0)
  have hg₂i : IntegrableOn (fun z => p.γ₁ * lyapunovWeight₃ p U k₂ (max z 0)) (Ioi 0) :=
    IntegrableOn.congr_fun (hα₃.const_mul p.γ₁) (fun z hz => by
      rw [max_eq_left (le_of_lt hz)]) measurableSet_Ioi
  have D2 := integral_mul_cohort_eq (c := p.γ₁ + p.γ₂)
    (f := fun η => p.q₁ * exposedProfile p k₁ 0 η)
    (g := fun z => p.γ₁ * lyapunovWeight₃ p U k₂ (max z 0)) (continuous_const.mul hêc) hg₂c
    (fun y hy => mul_nonneg hq₁ (hê0 y hy))
    (fun z _ => mul_nonneg hγ₁ (hα₃0 _ (le_max_right z 0))) hg₂i (add_nonneg hγ₁ hγ₂)
  have hL2 : EqOn (fun z => p.γ₁ * lyapunovWeight₃ p U k₂ (max z 0) *
      ∫ y in 0..z, p.q₁ * exposedProfile p k₁ 0 y * exp ((p.γ₁ + p.γ₂) * (y - z)))
      (fun y => p.γ₁ * quarantinedProfile p k₁ 0 y * lyapunovWeight₃ p U k₂ y) (Ioi 0) := by
    intro z hz
    simp only [max_eq_left (le_of_lt (mem_Ioi.1 hz)), quarantinedProfile]
    ring
  have hR2 : EqOn (fun y => p.q₁ * exposedProfile p k₁ 0 y *
      ∫ z in Ioi y, p.γ₁ * lyapunovWeight₃ p U k₂ (max z 0) * exp ((p.γ₁ + p.γ₂) * (y - z)))
      (fun y => p.q₁ * exposedProfile p k₁ 0 y * lyapunovWeight₂ p U k₂ y) (Ioi 0) := by
    intro y hy
    simp only [lyapunovWeight₂]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [max_eq_left (le_of_lt ((mem_Ioi.1 hy).trans (mem_Ioi.1 hz)))]
  have hC : IntegrableOn (fun y => p.q₁ * exposedProfile p k₁ 0 y * lyapunovWeight₂ p U k₂ y)
      (Ioi 0) :=
    IntegrableOn.congr_fun (D2.1.1 (IntegrableOn.congr_fun hB hL2.symm measurableSet_Ioi)) hR2
      measurableSet_Ioi
  have h2eq : ∫ y in Ioi 0, p.γ₁ * quarantinedProfile p k₁ 0 y * lyapunovWeight₃ p U k₂ y =
      ∫ y in Ioi 0, p.q₁ * exposedProfile p k₁ 0 y * lyapunovWeight₂ p U k₂ y := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hL2, D2.2,
      setIntegral_congr_fun measurableSet_Ioi hR2]
  -- Step 3: `∫ ê₀ (q₁ α₂ + μ₁ α₃) = ∫ k₁ α₁`.
  have hg₃c : Continuous fun z => p.q₁ * lyapunovWeight₂ p U k₂ (max z 0) +
      p.μ₁ * lyapunovWeight₃ p U k₂ (max z 0) :=
    (continuous_const.mul (hα₂c.comp_continuous hmax hmax0)).add
      (continuous_const.mul (hα₃c.comp_continuous hmax hmax0))
  have hg₃i : IntegrableOn (fun z => p.q₁ * lyapunovWeight₂ p U k₂ (max z 0) +
      p.μ₁ * lyapunovWeight₃ p U k₂ (max z 0)) (Ioi 0) :=
    IntegrableOn.congr_fun ((hα₂i.const_mul p.q₁).add (hα₃.const_mul p.μ₁)) (fun z hz => by
      simp only [Pi.add_apply, max_eq_left (le_of_lt (mem_Ioi.1 hz))]) measurableSet_Ioi
  have D3 := integral_mul_cohort_eq (c := p.μ₁ + p.q₁) (f := k₁)
    (g := fun z => p.q₁ * lyapunovWeight₂ p U k₂ (max z 0) +
      p.μ₁ * lyapunovWeight₃ p U k₂ (max z 0)) hk₁ hg₃c hk₁0
    (fun z _ => add_nonneg (mul_nonneg hq₁ (hα₂0 _ (le_max_right z 0)))
      (mul_nonneg hμ₁ (hα₃0 _ (le_max_right z 0)))) hg₃i (add_nonneg hμ₁ hq₁)
  have hL3 : EqOn (fun z => (p.q₁ * lyapunovWeight₂ p U k₂ (max z 0) +
      p.μ₁ * lyapunovWeight₃ p U k₂ (max z 0)) *
        ∫ y in 0..z, k₁ y * exp ((p.μ₁ + p.q₁) * (y - z)))
      (fun y => p.μ₁ * exposedProfile p k₁ 0 y * lyapunovWeight₃ p U k₂ y +
        p.q₁ * exposedProfile p k₁ 0 y * lyapunovWeight₂ p U k₂ y) (Ioi 0) := by
    intro z hz
    simp only [max_eq_left (le_of_lt (mem_Ioi.1 hz)), exposedProfile, susceptibleProfile_zero,
      mul_one]
    ring
  have hR3 : EqOn (fun y => k₁ y * ∫ z in Ioi y, (p.q₁ * lyapunovWeight₂ p U k₂ (max z 0) +
      p.μ₁ * lyapunovWeight₃ p U k₂ (max z 0)) * exp ((p.μ₁ + p.q₁) * (y - z)))
      (fun y => k₁ y * lyapunovWeight₁ p U k₂ y) (Ioi 0) := by
    intro y hy
    simp only [lyapunovWeight₁]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [max_eq_left (le_of_lt ((mem_Ioi.1 hy).trans (mem_Ioi.1 hz)))]
  have hint : IntegrableOn (fun a => k₁ a * lyapunovWeight₁ p U k₂ a) (Ioi 0) :=
    IntegrableOn.congr_fun (D3.1.1 (IntegrableOn.congr_fun (hA.add hC) hL3.symm
      measurableSet_Ioi)) hR3 measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hR3, ← D3.2,
    setIntegral_congr_fun measurableSet_Ioi hL3, integral_add hA hC, ← h2eq,
    ← integral_add hA hB, h1eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  ring

-- Derivative of the Lyapunov functional (Kumar and Abbas 2020, Eqs. (3.20)–(3.30), with the
-- weight `k₂` of their Eqs. (3.20)–(3.21) in the last factor), under the hypotheses of
-- `basic_reproduction_number`: `V̇(t) = (∫₀^∞ α₁ s k₁ da - 1) ∫₀^∞ k₂(b) i(b, t) U(b) db`, which is
-- at most `(R₀ - 1) ∫₀^∞ k₂(b) i(b, t) U(b) db`.
theorem hasDerivAt_lyapunovFunctional (hk₁ : Continuous k₁) (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a)
    (hR₀ : IntegrableOn (fun b => k₂ b * U b * infectiousProfile p k₁ 0 b) (Ioi 0))
    {s e q i : ℝ → ℝ → ℝ} (sol : IsSolution p U k₁ k₂ s e q i)
    (hfrac : ∀ a t, 0 ≤ a → 0 < t → 0 ≤ s a t ∧ s a t ≤ 1 ∧ 0 ≤ e a t ∧ e a t ≤ 1 ∧
      0 ≤ q a t ∧ q a t ≤ 1 ∧ 0 ≤ i a t ∧ i a t ≤ 1)
    {M : ℝ} (hM : ∀ a t, 0 < a → 0 < t →
      |deriv (e a) t| ≤ M ∧ |deriv (q a) t| ≤ M ∧ |deriv (i a) t| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lyapunovFunctional p U k₂ e q i)
      (((∫ a in Ioi 0, lyapunovWeight₁ p U k₂ a * s a t * k₁ a) - 1) *
        ∫ b in Ioi 0, k₂ b * i b t * U b) t ∧
    ((∫ a in Ioi 0, lyapunovWeight₁ p U k₂ a * s a t * k₁ a) - 1) *
        (∫ b in Ioi 0, k₂ b * i b t * U b) ≤
      (reproductionFunctional p U k₁ k₂ 0 - 1) * ∫ b in Ioi 0, k₂ b * i b t * U b := by
  -- Notation and the facts on the weights.
  set α₁ := lyapunovWeight₁ p U k₂ with hα₁def
  set α₂ := lyapunovWeight₂ p U k₂ with hα₂def
  set α₃ := lyapunovWeight₃ p U k₂ with hα₃def
  set H := ∫ b in Ioi 0, k₂ b * i b t * U b with hHdef
  have hα₁c := continuousOn_lyapunovWeight₁ hμ₁ hq₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃
  have hα₂c := continuousOn_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃
  have hα₃c := continuousOn_lyapunovWeight₃ hγ hk₂ hU hk₂U
  have hα₁i := integrableOn_lyapunovWeight₁ hμ₁ hq₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃
  have hα₂i := integrableOn_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃
  have hα₁0 : ∀ a, 0 ≤ a → 0 ≤ α₁ a := fun a ha => lyapunovWeight₁_nonneg hμ₁ hq₁ hγ₁ hk₂0 hU0 ha
  have hα₂0 : ∀ a, 0 ≤ a → 0 ≤ α₂ a := fun a ha => lyapunovWeight₂_nonneg hγ₁ hk₂0 hU0 ha
  have hα₃0 : ∀ a, 0 ≤ a → 0 ≤ α₃ a := fun a ha => lyapunovWeight₃_nonneg hk₂0 hU0 ha
  obtain ⟨hk₁α₁i, hk₁α₁⟩ := integral_mul_lyapunovWeight₁ hμ₁ hq₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0
    hk₂U hα₃ hk₁ hk₁0 hR₀
  have hαsum : IntegrableOn (fun a => α₁ a + α₂ a + α₃ a) (Ioi 0) := (hα₁i.add hα₂i).add hα₃
  have hφ : ∀ a t, forceOfInfection U k₁ k₂ (fun σ => i σ t) a =
      k₁ a * ∫ b in Ioi 0, k₂ b * i b t * U b := fun a t => by
    rw [forceOfInfection_eq]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only
    ring
  -- Continuity in age, for `t' > 0`.
  have hxc : ∀ t', 0 < t' → ContinuousOn (fun a => s a t') (Ioi 0) ∧
      ContinuousOn (fun a => e a t') (Ioi 0) ∧ ContinuousOn (fun a => q a t') (Ioi 0) ∧
      ContinuousOn (fun a => i a t') (Ioi 0) := fun t' ht' => by
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · exact (sol.differentiableAt_age a t' ha ht').1.continuousAt.continuousWithinAt
    · exact (sol.differentiableAt_age a t' ha ht').2.1.continuousAt.continuousWithinAt
    · exact (sol.differentiableAt_age a t' ha ht').2.2.1.continuousAt.continuousWithinAt
    · exact (sol.differentiableAt_age a t' ha ht').2.2.2.continuousAt.continuousWithinAt
  have hαc : ContinuousOn α₁ (Ioi 0) ∧ ContinuousOn α₂ (Ioi 0) ∧ ContinuousOn α₃ (Ioi 0) :=
    ⟨hα₁c.mono Ioi_subset_Ici_self, hα₂c.mono Ioi_subset_Ici_self,
      hα₃c.mono Ioi_subset_Ici_self⟩
  -- Step 1: differentiation under the integral sign.
  let F : ℝ → ℝ → ℝ := fun t' a => α₁ a * e a t' + α₂ a * q a t' + α₃ a * i a t'
  let F' : ℝ → ℝ → ℝ := fun t' a =>
    α₁ a * deriv (e a) t' + α₂ a * deriv (q a) t' + α₃ a * deriv (i a) t'
  have hF'meas : AEStronglyMeasurable (F' t) (volume.restrict (Ioi 0)) := by
    have hmeas : AEStronglyMeasurable (fun a =>
        α₁ a * (forceOfInfection U k₁ k₂ (fun σ => i σ t) a * s a t - (p.μ₁ + p.q₁) * e a t -
          deriv (fun a => e a t) a) +
        α₂ a * (p.q₁ * e a t - (p.γ₁ + p.γ₂) * q a t - deriv (fun a => q a t) a) +
        α₃ a * (p.μ₁ * e a t + p.γ₁ * q a t - p.γ * i a t - deriv (fun a => i a t) a))
        (volume.restrict (Ioi 0)) := by
      obtain ⟨hsc, hec, hqc, hic⟩ := hxc t ht
      simp_rw [hφ]
      have hd := fun (x : ℝ → ℝ → ℝ) =>
        (measurable_deriv (fun a => x a t)).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
      refine ((hαc.1.aestronglyMeasurable measurableSet_Ioi).mul ?_).add
        ((hαc.2.1.aestronglyMeasurable measurableSet_Ioi).mul ?_) |>.add
        ((hαc.2.2.aestronglyMeasurable measurableSet_Ioi).mul ?_)
      · refine AEStronglyMeasurable.sub ?_ (hd e)
        exact ((((hk₁.continuousOn.mul continuousOn_const).mul hsc).sub
          (continuousOn_const.mul hec)).aestronglyMeasurable measurableSet_Ioi)
      · exact AEStronglyMeasurable.sub (((continuousOn_const.mul hec).sub
          (continuousOn_const.mul hqc)).aestronglyMeasurable measurableSet_Ioi) (hd q)
      · exact AEStronglyMeasurable.sub ((((continuousOn_const.mul hec).add
          (continuousOn_const.mul hqc)).sub (continuousOn_const.mul hic)).aestronglyMeasurable
          measurableSet_Ioi) (hd i)
    refine hmeas.congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun a ha => ?_))
    simp only [F']
    rw [show deriv (e a) t = _ - deriv (fun a => e a t) a from
        eq_sub_of_add_eq (sol.pde_e a t ha ht),
      show deriv (q a) t = _ - deriv (fun a => q a t) a from
        eq_sub_of_add_eq (sol.pde_q a t ha ht),
      show deriv (i a) t = _ - deriv (fun a => i a t) a from
        eq_sub_of_add_eq (sol.pde_i a t ha ht)]
  have hFbound : ∀ t', 0 < t' → ∀ a, 0 < a → ‖F' t' a‖ ≤ M * (α₁ a + α₂ a + α₃ a) := by
    intro t' ht' a ha
    obtain ⟨hb1, hb2, hb3⟩ := hM a t' ha ht'
    have ha0 := le_of_lt ha
    have h1 := hα₁0 a ha0
    have h2 := hα₂0 a ha0
    have h3 := hα₃0 a ha0
    calc ‖F' t' a‖ ≤ α₁ a * |deriv (e a) t'| + α₂ a * |deriv (q a) t'| +
          α₃ a * |deriv (i a) t'| := by
          simp only [F', Real.norm_eq_abs]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_nonneg h1]
          · rw [abs_mul, abs_of_nonneg h2]
          · rw [abs_mul, abs_of_nonneg h3]
      _ ≤ α₁ a * M + α₂ a * M + α₃ a * M := by gcongr
      _ = M * (α₁ a + α₂ a + α₃ a) := by ring
  have hFabs : ∀ t', 0 < t' → ∀ a, 0 ≤ a → |F t' a| ≤ α₁ a + α₂ a + α₃ a := by
    intro t' ht' a ha
    obtain ⟨-, -, he0, he1, hq0, hq1, hi0, hi1⟩ := hfrac a t' ha ht'
    have h1 := hα₁0 a ha
    have h2 := hα₂0 a ha
    have h3 := hα₃0 a ha
    simp only [F]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he1 h1, mul_le_mul_of_nonneg_left hq1 h2,
      mul_le_mul_of_nonneg_left hi1 h3]
  have hFmeas : ∀ t', 0 < t' → AEStronglyMeasurable (F t') (volume.restrict (Ioi 0)) := by
    intro t' ht'
    obtain ⟨-, hec, hqc, hic⟩ := hxc t' ht'
    exact (((hαc.1.mul hec).add (hαc.2.1.mul hqc)).add (hαc.2.2.mul hic)).aestronglyMeasurable
      measurableSet_Ioi
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (x₀ := t) (bound := fun a => M * (α₁ a + α₂ a + α₃ a))
    (Ioi_mem_nhds ht) (Filter.eventually_of_mem (Ioi_mem_nhds ht) hFmeas)
    (hαsum.mono' (hFmeas t ht) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun a ha => by
        rw [Real.norm_eq_abs]; exact hFabs t ht a (le_of_lt ha))))
    hF'meas ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun a ha t' ht' => hFbound t' ht' a ha))
    (hαsum.const_mul M)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha t' ht' => by
      obtain ⟨-, h2, h3, h4⟩ := sol.differentiableAt_time a t' ha ht'
      exact ((h2.hasDerivAt.const_mul (α₁ a)).add (h3.hasDerivAt.const_mul (α₂ a))).add
        (h4.hasDerivAt.const_mul (α₃ a))))
  obtain ⟨hF'int, hV⟩ := hdiff
  -- Step 2: integration by parts in age at time `t`.
  let f : ℝ → ℝ := F t
  let f' : ℝ → ℝ := fun a => α₁ a * (k₁ a * H * s a t) - k₂ a * U a * i a t - F' t a
  obtain ⟨hsc, hec, hqc, hic⟩ := hxc t ht
  have hI1 : IntegrableOn (fun a => α₁ a * (k₁ a * H * s a t)) (Ioi 0) := by
    refine (hk₁α₁i.const_mul |H|).mono' ((hαc.1.mul ((hk₁.continuousOn.mul
      continuousOn_const).mul hsc)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => ?_)
    obtain ⟨hs0, hs1, -⟩ := hfrac a t (le_of_lt ha) ht
    have h1 := hα₁0 a (le_of_lt ha)
    have h2 := hk₁0 a (le_of_lt ha)
    rw [Real.norm_eq_abs, show α₁ a * (k₁ a * H * s a t) = (k₁ a * α₁ a) * s a t * H by ring,
      abs_mul, abs_mul, abs_of_nonneg (mul_nonneg h2 h1), abs_of_nonneg hs0]
    have : k₁ a * α₁ a * s a t ≤ k₁ a * α₁ a := by
      nlinarith [mul_nonneg h2 h1]
    nlinarith [abs_nonneg H, mul_nonneg h2 h1]
  have hI2 : IntegrableOn (fun a => k₂ a * U a * i a t) (Ioi 0) := by
    refine hk₂U.mono' (((hk₂.continuousOn.mul hU.continuousOn).mul hic).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => ?_)
    obtain ⟨-, -, -, -, -, -, hi0, hi1⟩ := hfrac a t (le_of_lt ha) ht
    have h := mul_nonneg (hk₂0 a (le_of_lt ha)) (hU0 a (le_of_lt ha))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h hi0)]
    nlinarith
  have hf'int : IntegrableOn f' (Ioi 0) := (hI1.sub hI2).sub hF'int
  have hfderiv : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt f (f' a) a := by
    intro a ha
    have ha' : (0 : ℝ) < a := ha
    obtain ⟨-, he, hq, hi⟩ := sol.differentiableAt_age a t ha' ht
    have h := (((hasDerivAt_lyapunovWeight₁ hμ₁ hq₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃
      ha').mul he.hasDerivAt).add ((hasDerivAt_lyapunovWeight₂ hγ₁ hγ₂ hγ hk₂ hU hk₂U hα₃
      ha').mul hq.hasDerivAt)).add ((hasDerivAt_lyapunovWeight₃ hγ hk₂ hU hk₂U ha').mul
      hi.hasDerivAt)
    refine h.congr_deriv ?_
    have pe := sol.pde_e a t ha' ht
    have pq := sol.pde_q a t ha' ht
    have pi := sol.pde_i a t ha' ht
    rw [hφ] at pe
    simp only [f', F']
    linear_combination (α₁ a) * pe + (α₂ a) * pq + (α₃ a) * pi
  have hfcont : ContinuousWithinAt f (Ici 0) 0 :=
    (((hα₁c 0 self_mem_Ici).mul (sol.continuousWithinAt_e t ht)).add
      ((hα₂c 0 self_mem_Ici).mul (sol.continuousWithinAt_q t ht))).add
      ((hα₃c 0 self_mem_Ici).mul (sol.continuousWithinAt_i t ht))
  have hftend : Tendsto f atTop (𝓝 0) := by
    have hsum : Tendsto (fun a => α₁ a + α₂ a + α₃ a) atTop (𝓝 0) := by
      simpa using ((tendsto_lyapunovWeight₁ hμ₁ hq₁ hγ₁ hγ₂ hγ hk₂ hU hk₂0 hU0 hk₂U hα₃).add
        (tendsto_lyapunovWeight₂ hγ₁ hγ₂ hk₂0 hU0 hα₃)).add
        (tendsto_lyapunovWeight₃ hγ hk₂0 hU0 hk₂U)
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [eventually_ge_atTop 0] with a ha
    rw [Real.norm_eq_abs]
    exact hFabs t ht a ha
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hfcont hfderiv hf'int hftend
  have hf0 : f 0 = 0 := by
    simp only [f, F, sol.e_zero t ht, sol.q_zero t ht, sol.i_zero t ht, mul_zero, add_zero]
  rw [hf0, sub_zero] at hFTC
  -- Step 3: assemble.
  have hint_eq : ∫ a in Ioi 0, F' t a =
      H * (∫ a in Ioi 0, α₁ a * s a t * k₁ a) - H := by
    have e1 : ∫ a in Ioi 0, f' a = (∫ a in Ioi 0, α₁ a * (k₁ a * H * s a t)) -
        (∫ a in Ioi 0, k₂ a * U a * i a t) - ∫ a in Ioi 0, F' t a := by
      have h1 := integral_sub hI1 hI2
      have h2 := integral_sub (hI1.sub hI2) hF'int
      simp only [Pi.sub_apply] at h1 h2
      change ∫ a in Ioi 0, (α₁ a * (k₁ a * H * s a t) - k₂ a * U a * i a t - F' t a) = _
      rw [h2, h1]
    have h := hFTC
    rw [e1] at h
    have hk : ∫ a in Ioi 0, k₂ a * U a * i a t = H := by
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only
      ring
    have hs : ∫ a in Ioi 0, α₁ a * (k₁ a * H * s a t) =
        H * ∫ a in Ioi 0, α₁ a * s a t * k₁ a := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only
      ring
    rw [hk, hs] at h
    linarith
  refine ⟨?_, ?_⟩
  · have : HasDerivAt (lyapunovFunctional p U k₂ e q i) (∫ a in Ioi 0, F' t a) t := hV
    convert this using 1
    rw [hint_eq]
    ring
  · have hH0 : 0 ≤ H := setIntegral_nonneg measurableSet_Ioi fun b hb =>
      mul_nonneg (mul_nonneg (hk₂0 b (le_of_lt hb)) (hfrac b t (le_of_lt hb) ht).2.2.2.2.2.2.1)
        (hU0 b (le_of_lt hb))
    have hle : ∫ a in Ioi 0, α₁ a * s a t * k₁ a ≤ reproductionFunctional p U k₁ k₂ 0 := by
      rw [← hk₁α₁]
      have hI1' : IntegrableOn (fun a => α₁ a * s a t * k₁ a) (Ioi 0) := by
        refine hk₁α₁i.mono' ((hαc.1.mul hsc).mul hk₁.continuousOn |>.aestronglyMeasurable
          measurableSet_Ioi) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => ?_)
        obtain ⟨hs0, hs1, -⟩ := hfrac a t (le_of_lt ha) ht
        have h1 := hα₁0 a (le_of_lt ha)
        have h2 := hk₁0 a (le_of_lt ha)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [mul_nonneg h1 h2]
      refine setIntegral_mono_on hI1' hk₁α₁i measurableSet_Ioi fun a ha => ?_
      obtain ⟨hs0, hs1, -⟩ := hfrac a t (le_of_lt ha) ht
      have h1 := hα₁0 a (le_of_lt ha)
      have h2 := hk₁0 a (le_of_lt ha)
      nlinarith [mul_nonneg h1 h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hH0

end Weights

/-! ### Constant mortality and homogeneous mixing -/

-- The integrand of `𝓡₁` in cohort form.
private theorem directIntegrand_eq (p : Rates) (U k₁ k₂ : ℝ → ℝ) (b : ℝ) :
    k₂ b * U b * exp (-(p.γ * b)) *
        (∫ σ in 0..b, p.μ₁ * exp ((p.γ - p.μ₁ - p.q₁) * σ) *
          ∫ y in 0..σ, k₁ y * exp ((p.μ₁ + p.q₁) * y)) =
      k₂ b * U b * ∫ σ in 0..b, p.μ₁ * exposedProfile p k₁ 0 σ * exp (p.γ * (σ - b)) := by
  rw [cohort_eq_exp_mul, mul_assoc (k₂ b * U b)]
  congr 2
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [exposedProfile_zero]
  rw [show (p.γ - p.μ₁ - p.q₁) * σ = -((p.μ₁ + p.q₁) * σ) + p.γ * σ by ring, exp_add]
  ring

-- The integrand of `𝓡₂` in cohort form.
private theorem quarantineIntegrand_eq (p : Rates) (U k₁ k₂ : ℝ → ℝ) (x : ℝ) :
    k₂ x * U x * exp (-(p.γ * x)) *
        (∫ y in 0..x, p.γ₁ * exp ((p.γ - p.γ₁ - p.γ₂) * y) *
          ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
            ∫ a in 0..z, k₁ a * exp ((p.μ₁ + p.q₁) * a)) =
      k₂ x * U x * ∫ y in 0..x, p.γ₁ * quarantinedProfile p k₁ 0 y * exp (p.γ * (y - x)) := by
  rw [cohort_eq_exp_mul, mul_assoc (k₂ x * U x)]
  congr 2
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [quarantinedProfile_zero]
  rw [show (p.γ - p.γ₁ - p.γ₂) * y = -((p.γ₁ + p.γ₂) * y) + p.γ * y by ring, exp_add]
  ring

-- `F(0) = 𝓡₁ + 𝓡₂` from the integrability of the integrand of `F(0)` alone, for nonnegative data.
theorem reproductionFunctional_zero_of_nonneg (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁)
    (hγ₁ : 0 ≤ p.γ₁) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) (hU : Continuous U)
    (hk₁0 : ∀ a, 0 ≤ a → 0 ≤ k₁ a) (hk₂0 : ∀ a, 0 ≤ a → 0 ≤ k₂ a)
    (hU0 : ∀ a, 0 ≤ a → 0 ≤ U a)
    (hR₀ : IntegrableOn (fun b => k₂ b * U b * infectiousProfile p k₁ 0 b) (Ioi 0)) :
    reproductionFunctional p U k₁ k₂ 0 =
      directReproduction p U k₁ k₂ + quarantineReproduction p U k₁ k₂ := by
  have hêc := continuous_exposedProfile (p := p) hk₁ 0
  have hqhc := continuous_quarantinedProfile (p := p) hk₁ 0
  have h1c : Continuous fun σ => p.μ₁ * exposedProfile p k₁ 0 σ := continuous_const.mul hêc
  have h2c : Continuous fun σ => p.γ₁ * quarantinedProfile p k₁ 0 σ := continuous_const.mul hqhc
  -- The two routes of the infectious profile.
  have hsplit : ∀ b, infectiousProfile p k₁ 0 b =
      (∫ σ in 0..b, p.μ₁ * exposedProfile p k₁ 0 σ * exp (p.γ * (σ - b))) +
        ∫ σ in 0..b, p.γ₁ * quarantinedProfile p k₁ 0 σ * exp (p.γ * (σ - b)) := fun b => by
    rw [infectiousProfile, ← intervalIntegral.integral_add
      (f := fun σ => p.μ₁ * exposedProfile p k₁ 0 σ * exp (p.γ * (σ - b)))
      (g := fun σ => p.γ₁ * quarantinedProfile p k₁ 0 σ * exp (p.γ * (σ - b)))
      ((h1c.mul (by fun_prop)).intervalIntegrable _ _)
      ((h2c.mul (by fun_prop)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun σ _ => by ring
  have hn1 : ∀ b, 0 ≤ b → 0 ≤ ∫ σ in 0..b, p.μ₁ * exposedProfile p k₁ 0 σ * exp (p.γ * (σ - b)) :=
    fun b hb => intervalIntegral.integral_nonneg hb fun σ hσ =>
      mul_nonneg (mul_nonneg hμ₁ (exposedProfile_nonneg hk₁0 0 hσ.1)) (exp_pos _).le
  have hn2 : ∀ b, 0 ≤ b →
      0 ≤ ∫ σ in 0..b, p.γ₁ * quarantinedProfile p k₁ 0 σ * exp (p.γ * (σ - b)) :=
    fun b hb => intervalIntegral.integral_nonneg hb fun σ hσ =>
      mul_nonneg (mul_nonneg hγ₁ (quarantinedProfile_nonneg hq₁ hk₁0 0 hσ.1)) (exp_pos _).le
  have hc1 := continuous_cohort h1c p.γ
  have hc2 := continuous_cohort h2c p.γ
  refine reproductionFunctional_zero hk₁ ?_ ?_
  · refine hR₀.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun b hb => ?_))
    · refine (Continuous.aestronglyMeasurable ?_).congr (Eventually.of_forall fun b =>
        (directIntegrand_eq p U k₁ k₂ b).symm)
      exact (hk₂.mul hU).mul hc1
    · have hkU := mul_nonneg (hk₂0 b (le_of_lt hb)) (hU0 b (le_of_lt hb))
      rw [directIntegrand_eq, Real.norm_of_nonneg (mul_nonneg hkU (hn1 b (le_of_lt hb))),
        hsplit b]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn2 b (le_of_lt hb))) hkU
  · refine hR₀.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun b hb => ?_))
    · refine (Continuous.aestronglyMeasurable ?_).congr (Eventually.of_forall fun b =>
        (quarantineIntegrand_eq p U k₁ k₂ b).symm)
      exact (hk₂.mul hU).mul hc2
    · have hkU := mul_nonneg (hk₂0 b (le_of_lt hb)) (hU0 b (le_of_lt hb))
      rw [quarantineIntegrand_eq, Real.norm_of_nonneg (mul_nonneg hkU (hn2 b (le_of_lt hb))),
        hsplit b]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn1 b (le_of_lt hb))) hkU

-- `∫_{(y, ∞)} e^{-μ z} e^{c (y - z)} dz = e^{-μ y} / (μ + c)` for `μ + c > 0`.
private theorem integral_exp_mul_exp_Ioi {μ c : ℝ} (h : 0 < μ + c) (y : ℝ) :
    ∫ z in Ioi y, exp (-(μ * z)) * exp (c * (y - z)) = exp (-(μ * y)) / (μ + c) := by
  have : ∀ z, exp (-(μ * z)) * exp (c * (y - z)) = exp (c * y) * exp (-(μ + c) * z) := by
    intro z
    rw [← exp_add, ← exp_add]
    ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), ← mul_div_assoc, mul_neg,
    ← exp_add, neg_div_neg_eq]
  ring_nf

private theorem integrableOn_exp_neg_mul {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun z => exp (-(μ * z))) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -μ) (by linarith) 0

-- `∫₀^∞ e^{-μ z} x̂(z) dz = (∫₀^∞ e^{-μ y} f(y) dy) / (μ + c)` for the solution `x̂` of
-- `x' = f - c x`, `x(0) = 0`, with `f ≥ 0` continuous and `μ > 0`, `c ≥ 0`; both sides are
-- integrable together.
private theorem laplace_cohort {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y)
    {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) :
    (IntegrableOn (fun z => exp (-(μ * z)) * ∫ y in 0..z, f y * exp (c * (y - z))) (Ioi 0) ↔
      IntegrableOn (fun y => f y * exp (-(μ * y))) (Ioi 0)) ∧
    ∫ z in Ioi 0, exp (-(μ * z)) * (∫ y in 0..z, f y * exp (c * (y - z))) =
      (∫ y in Ioi 0, f y * exp (-(μ * y))) / (μ + c) := by
  have D := integral_mul_cohort_eq (c := c) (f := f) (g := fun z => exp (-(μ * z))) hf
    (by fun_prop) hf0 (fun z _ => (exp_pos _).le) (integrableOn_exp_neg_mul hμ) hc
  have hb : ∀ y, f y * ∫ z in Ioi y, exp (-(μ * z)) * exp (c * (y - z)) =
      (μ + c)⁻¹ * (f y * exp (-(μ * y))) := fun y => by
    rw [integral_exp_mul_exp_Ioi (by linarith) y]
    ring
  simp_rw [hb] at D
  refine ⟨D.1.trans ⟨fun h => ?_, fun h => h.const_mul _⟩, ?_⟩
  · have := h.const_mul (μ + c)
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
    have : μ + c ≠ 0 := by linarith
    field_simp
  · rw [D.2, integral_const_mul]
    ring

-- **Constant mortality and homogeneous mixing** (Kumar and Abbas 2020, Section 3.2). Let the
-- rates be nonnegative, the mortality be constant `μ > 0`, so that `U(a) = μ e^{-μ a}`, and the
-- mixing be homogeneous, `k₁ ≡ 1` and `k₂ ≡ κ`. Then
-- `𝓡₁ = κ μ₁ / ((μ + γ)(μ + μ₁ + q₁))`, `𝓡₂ = κ γ₁ q₁ / ((μ + γ)(μ + γ₁ + γ₂)(μ + μ₁ + q₁))` and
-- `R₀ = F(0) = 𝓡₁ + 𝓡₂`; without quarantine (`q₁ = 0`), `R₀ = κ μ₁ / ((μ + γ)(μ + μ₁))`.
theorem reproduction_of_constant (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁) (hγ₁ : 0 ≤ p.γ₁)
    (hγ₂ : 0 ≤ p.γ₂) (hγ : 0 ≤ p.γ) {μ : ℝ} (hμ : 0 < μ) (κ : ℝ) :
    directReproduction p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) =
      κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) ∧
    quarantineReproduction p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) =
      κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁)) ∧
    reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) 0 =
      κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) +
        κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁)) ∧
    (p.q₁ = 0 →
      reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) 0 =
        κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁))) := by
  have hc1 : 0 ≤ p.μ₁ + p.q₁ := add_nonneg hμ₁ hq₁
  have hc2 : 0 ≤ p.γ₁ + p.γ₂ := add_nonneg hγ₁ hγ₂
  have hk : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have hêc := continuous_exposedProfile (p := p) hk 0
  have hqhc := continuous_quarantinedProfile (p := p) hk 0
  have hê0 : ∀ y, 0 ≤ y → 0 ≤ exposedProfile p (fun _ => 1) 0 y := fun y hy =>
    exposedProfile_nonneg (fun _ _ => zero_le_one) 0 hy
  have hqh0 : ∀ y, 0 ≤ y → 0 ≤ quarantinedProfile p (fun _ => 1) 0 y := fun y hy =>
    quarantinedProfile_nonneg hq₁ (fun _ _ => zero_le_one) 0 hy
  -- `∫ e^{-μ ·} ê₀ = 1 / (μ (μ + μ₁ + q₁))`.
  have hE := laplace_cohort (f := fun _ => (1 : ℝ)) hk (fun _ _ => zero_le_one) hμ hc1
  have hexpI : ∫ y in Ioi 0, exp (-(μ * y)) = 1 / μ := by
    simpa [neg_mul] using integral_exp_mul_Ioi (a := -μ) (by linarith) 0
  have hê_eq : ∀ z, exposedProfile p (fun _ => 1) 0 z =
      ∫ y in 0..z, exp ((p.μ₁ + p.q₁) * (y - z)) := fun z => by
    simp [exposedProfile, susceptibleProfile_zero]
  simp_rw [one_mul] at hE
  simp_rw [← hê_eq] at hE
  have hEi : IntegrableOn (fun z => exp (-(μ * z)) * exposedProfile p (fun _ => 1) 0 z)
      (Ioi 0) := hE.1.2 (integrableOn_exp_neg_mul hμ)
  have hEv : ∫ z in Ioi 0, exp (-(μ * z)) * exposedProfile p (fun _ => 1) 0 z =
      1 / (μ * (μ + (p.μ₁ + p.q₁))) := by
    rw [hE.2, hexpI]
    field_simp
  -- `∫ e^{-μ ·} q̂₀ = q₁ / ((μ + γ₁ + γ₂) μ (μ + μ₁ + q₁))`.
  have hQ := laplace_cohort (f := fun η => p.q₁ * exposedProfile p (fun _ => 1) 0 η)
    (continuous_const.mul hêc) (fun y hy => mul_nonneg hq₁ (hê0 y hy)) hμ hc2
  have hfE : IntegrableOn (fun y => p.q₁ * exposedProfile p (fun _ => 1) 0 y * exp (-(μ * y)))
      (Ioi 0) :=
    IntegrableOn.congr_fun (hEi.const_mul p.q₁) (fun y _ => by ring) measurableSet_Ioi
  have hQi : IntegrableOn (fun z => exp (-(μ * z)) * quarantinedProfile p (fun _ => 1) 0 z)
      (Ioi 0) := hQ.1.2 hfE
  have hQv : ∫ z in Ioi 0, exp (-(μ * z)) * quarantinedProfile p (fun _ => 1) 0 z =
      p.q₁ * (1 / (μ * (μ + (p.μ₁ + p.q₁)))) / (μ + (p.γ₁ + p.γ₂)) := by
    have : ∫ y in Ioi 0, p.q₁ * exposedProfile p (fun _ => 1) 0 y * exp (-(μ * y)) =
        p.q₁ * ∫ z in Ioi 0, exp (-(μ * z)) * exposedProfile p (fun _ => 1) 0 z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    rw [show quarantinedProfile p (fun _ => 1) 0 = fun z =>
      ∫ y in 0..z, p.q₁ * exposedProfile p (fun _ => 1) 0 y * exp ((p.γ₁ + p.γ₂) * (y - z))
      from rfl, hQ.2, this, hEv]
  -- `𝓡₁` and `𝓡₂` with `κ = 1`, by duality with the weight `U`.
  have hUb : ∀ y, ∫ z in Ioi y, μ * exp (-(μ * z)) * exp (p.γ * (y - z)) =
      μ * exp (-(μ * y)) / (μ + p.γ) := fun y => by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_exp_mul_exp_Ioi (by linarith) y]
    ring
  have hUc : Continuous fun z => μ * exp (-(μ * z)) := by fun_prop
  have hU0 : ∀ z, 0 ≤ z → 0 ≤ μ * exp (-(μ * z)) := fun z _ => by positivity
  have hUi : IntegrableOn (fun z => μ * exp (-(μ * z))) (Ioi 0) :=
    (integrableOn_exp_neg_mul hμ).const_mul μ
  have D1 := integral_mul_cohort_eq (c := p.γ)
    (f := fun σ => p.μ₁ * exposedProfile p (fun _ => 1) 0 σ)
    (continuous_const.mul hêc) hUc (fun y hy => mul_nonneg hμ₁ (hê0 y hy)) hU0 hUi hγ
  have D2 := integral_mul_cohort_eq (c := p.γ)
    (f := fun σ => p.γ₁ * quarantinedProfile p (fun _ => 1) 0 σ)
    (continuous_const.mul hqhc) hUc (fun y hy => mul_nonneg hγ₁ (hqh0 y hy)) hU0 hUi hγ
  simp_rw [hUb] at D1 D2
  have hR1i : IntegrableOn (fun y => p.μ₁ * exposedProfile p (fun _ => 1) 0 y *
      (μ * exp (-(μ * y)) / (μ + p.γ))) (Ioi 0) :=
    IntegrableOn.congr_fun (hEi.const_mul (p.μ₁ * μ / (μ + p.γ))) (fun y _ => by ring)
      measurableSet_Ioi
  have hR2i : IntegrableOn (fun y => p.γ₁ * quarantinedProfile p (fun _ => 1) 0 y *
      (μ * exp (-(μ * y)) / (μ + p.γ))) (Ioi 0) :=
    IntegrableOn.congr_fun (hQi.const_mul (p.γ₁ * μ / (μ + p.γ))) (fun y _ => by ring)
      measurableSet_Ioi
  have hR1v : ∫ y in Ioi 0, p.μ₁ * exposedProfile p (fun _ => 1) 0 y *
      (μ * exp (-(μ * y)) / (μ + p.γ)) =
      p.μ₁ * μ / (μ + p.γ) * (1 / (μ * (μ + (p.μ₁ + p.q₁)))) := by
    rw [← hEv, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  have hR2v : ∫ y in Ioi 0, p.γ₁ * quarantinedProfile p (fun _ => 1) 0 y *
      (μ * exp (-(μ * y)) / (μ + p.γ)) =
      p.γ₁ * μ / (μ + p.γ) * (p.q₁ * (1 / (μ * (μ + (p.μ₁ + p.q₁)))) / (μ + (p.γ₁ + p.γ₂))) := by
    rw [← hQv, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  -- Back to the page's integrands.
  have hA : ∀ κ : ℝ, (fun b => κ * (μ * exp (-(μ * b))) * exp (-(p.γ * b)) *
      ∫ σ in 0..b, p.μ₁ * exp ((p.γ - p.μ₁ - p.q₁) * σ) *
        ∫ y in 0..σ, (1 : ℝ) * exp ((p.μ₁ + p.q₁) * y)) = fun b => κ * (μ * exp (-(μ * b)) *
      ∫ σ in 0..b, p.μ₁ * exposedProfile p (fun _ => 1) 0 σ * exp (p.γ * (σ - b))) := fun κ => by
    funext b
    have := directIntegrand_eq p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) b
    rw [this]
    ring
  have hB : ∀ κ : ℝ, (fun x => κ * (μ * exp (-(μ * x))) * exp (-(p.γ * x)) *
      ∫ y in 0..x, p.γ₁ * exp ((p.γ - p.γ₁ - p.γ₂) * y) *
        ∫ z in 0..y, p.q₁ * exp ((p.γ₁ + p.γ₂ - p.μ₁ - p.q₁) * z) *
          ∫ a in 0..z, (1 : ℝ) * exp ((p.μ₁ + p.q₁) * a)) = fun x => κ * (μ * exp (-(μ * x)) *
      ∫ y in 0..x, p.γ₁ * quarantinedProfile p (fun _ => 1) 0 y * exp (p.γ * (y - x))) :=
    fun κ => by
    funext x
    have := quarantineIntegrand_eq p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) x
    rw [this]
    ring
  have hRd : directReproduction p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) =
      κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) := by
    rw [directReproduction, hA κ, integral_const_mul, D1.2, hR1v]
    field_simp
    ring
  have hRq : quarantineReproduction p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) =
      κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁)) := by
    rw [quarantineReproduction, hB κ, integral_const_mul, D2.2, hR2v]
    field_simp
    ring
  have hF : reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) 0 =
      κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) +
        κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁)) := by
    rw [reproductionFunctional_zero hk, hRd, hRq]
    · rw [hA κ]
      exact (D1.1.2 hR1i).const_mul κ
    · rw [hB κ]
      exact (D2.1.2 hR2i).const_mul κ
  refine ⟨hRd, hRq, hF, fun h0 => ?_⟩
  rw [hF, h0]
  simp

-- `α₃` is integrable when `γ > 0`.
theorem integrableOn_lyapunovWeight₃_of_pos (hγ : 0 < p.γ)
    (hk₂ : Continuous k₂) (hU : Continuous U) (hk₂0 : ∀ a, 0 ≤ a → 0 ≤ k₂ a)
    (hU0 : ∀ a, 0 ≤ a → 0 ≤ U a) (hk₂U : IntegrableOn (fun x => k₂ x * U x) (Ioi 0)) :
    IntegrableOn (lyapunovWeight₃ p U k₂) (Ioi 0) :=
  integrableOn_backward (g := fun x => k₂ x * U x) (hk₂.mul hU).continuousOn
    (fun z hz => mul_nonneg (hk₂0 z hz) (hU0 z hz)) hk₂U hγ

-- The exposed and quarantined profiles for `U(a) = μ e^{-μ a}`, `k₁ ≡ 1`, at level `h ≥ 0`,
-- against `e^{-μ ·}`.
theorem laplace_profiles (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁) (hγ₁ : 0 ≤ p.γ₁)
    (hγ₂ : 0 ≤ p.γ₂) {μ h : ℝ} (hμ : 0 < μ) (hh : 0 ≤ h) :
    IntegrableOn (fun z => exp (-(μ * z)) * exposedProfile p (fun _ => 1) h z) (Ioi 0) ∧
    ∫ z in Ioi 0, exp (-(μ * z)) * exposedProfile p (fun _ => 1) h z =
      1 / ((μ + h) * (μ + (p.μ₁ + p.q₁))) ∧
    IntegrableOn (fun z => exp (-(μ * z)) * quarantinedProfile p (fun _ => 1) h z) (Ioi 0) ∧
    ∫ z in Ioi 0, exp (-(μ * z)) * quarantinedProfile p (fun _ => 1) h z =
      p.q₁ / ((μ + h) * (μ + (p.μ₁ + p.q₁)) * (μ + (p.γ₁ + p.γ₂))) := by
  have hS : ∀ y, (1 : ℝ) * susceptibleProfile (fun _ => 1) h y = exp (-(h * y)) := fun y => by
    simp [susceptibleProfile, mul_comm]
  have hE := laplace_cohort (f := fun y => exp (-(h * y))) (by fun_prop)
    (fun _ _ => (exp_pos _).le) hμ (add_nonneg hμ₁ hq₁)
  have hê : ∀ z, exposedProfile p (fun _ => 1) h z =
      ∫ y in 0..z, exp (-(h * y)) * exp ((p.μ₁ + p.q₁) * (y - z)) := fun z => by
    simp only [exposedProfile, hS]
  simp_rw [← hê] at hE
  have hexp : ∀ y, exp (-(h * y)) * exp (-(μ * y)) = exp (-((μ + h) * y)) := fun y => by
    rw [← exp_add]
    ring_nf
  simp_rw [hexp] at hE
  have hint : IntegrableOn (fun y => exp (-((μ + h) * y))) (Ioi 0) :=
    integrableOn_exp_neg_mul (by linarith)
  have hval : ∫ y in Ioi 0, exp (-((μ + h) * y)) = 1 / (μ + h) := by
    have := integral_exp_mul_Ioi (a := -(μ + h)) (by linarith) 0
    simp only [neg_mul, mul_zero, exp_zero] at this
    rw [this, neg_div_neg_eq]
  have hEi := hE.1.2 hint
  have hEv : ∫ z in Ioi 0, exp (-(μ * z)) * exposedProfile p (fun _ => 1) h z =
      1 / ((μ + h) * (μ + (p.μ₁ + p.q₁))) := by
    rw [hE.2, hval]
    field_simp
  have hêc := continuous_exposedProfile (p := p) (k₁ := fun _ => 1) continuous_const h
  have hQ := laplace_cohort (f := fun η => p.q₁ * exposedProfile p (fun _ => 1) h η)
    (continuous_const.mul hêc)
    (fun y hy => mul_nonneg hq₁ (exposedProfile_nonneg (fun _ _ => zero_le_one) h hy)) hμ
    (add_nonneg hγ₁ hγ₂)
  have hfE : IntegrableOn (fun y => p.q₁ * exposedProfile p (fun _ => 1) h y * exp (-(μ * y)))
      (Ioi 0) :=
    IntegrableOn.congr_fun (hEi.const_mul p.q₁) (fun y _ => by ring) measurableSet_Ioi
  refine ⟨hEi, hEv, hQ.1.2 hfE, ?_⟩
  have : ∫ y in Ioi 0, p.q₁ * exposedProfile p (fun _ => 1) h y * exp (-(μ * y)) =
      p.q₁ * ∫ z in Ioi 0, exp (-(μ * z)) * exposedProfile p (fun _ => 1) h z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  rw [show quarantinedProfile p (fun _ => 1) h = fun z =>
    ∫ y in 0..z, p.q₁ * exposedProfile p (fun _ => 1) h y * exp ((p.γ₁ + p.γ₂) * (y - z))
    from rfl, hQ.2, this, hEv]
  field_simp

-- For `U(a) = μ e^{-μ a}`, `k₁ ≡ 1`, `k₂ ≡ κ` and `h ≥ 0`, the integrand of `F(h)` is integrable
-- and `F(h) = μ / (μ + h) · R₀`, with `R₀ = 𝓡₁ + 𝓡₂` the closed form of `reproduction_of_constant`.
-- So `F(h) = 1` has the root `h = μ (R₀ - 1)` exactly when `R₀ > 1`.
theorem reproductionFunctional_constant (hμ₁ : 0 ≤ p.μ₁) (hq₁ : 0 ≤ p.q₁)
    (hγ₁ : 0 ≤ p.γ₁) (hγ₂ : 0 ≤ p.γ₂) (hγ : 0 ≤ p.γ) {μ h : ℝ} (hμ : 0 < μ) (hh : 0 ≤ h)
    (κ : ℝ) :
    IntegrableOn (fun b => κ * (μ * exp (-(μ * b))) * infectiousProfile p (fun _ => 1) h b)
      (Ioi 0) ∧
    reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) h =
      μ / (μ + h) * (κ * p.μ₁ / ((μ + p.γ) * (μ + p.μ₁ + p.q₁)) +
        κ * p.γ₁ * p.q₁ / ((μ + p.γ) * (μ + p.γ₁ + p.γ₂) * (μ + p.μ₁ + p.q₁))) := by
  obtain ⟨hEi, hEv, hQi, hQv⟩ := laplace_profiles hμ₁ hq₁ hγ₁ hγ₂ hμ hh
  have hêc := continuous_exposedProfile (p := p) (k₁ := fun _ => 1) continuous_const h
  have hqc := continuous_quarantinedProfile (p := p) (k₁ := fun _ => 1) continuous_const h
  have hI := laplace_cohort (c := p.γ)
    (f := fun σ => p.μ₁ * exposedProfile p (fun _ => 1) h σ +
      p.γ₁ * quarantinedProfile p (fun _ => 1) h σ)
    ((continuous_const.mul hêc).add (continuous_const.mul hqc))
    (fun y hy => add_nonneg
      (mul_nonneg hμ₁ (exposedProfile_nonneg (fun _ _ => zero_le_one) h hy))
      (mul_nonneg hγ₁ (quarantinedProfile_nonneg hq₁ (fun _ _ => zero_le_one) h hy))) hμ hγ
  have hfi : IntegrableOn (fun y => (p.μ₁ * exposedProfile p (fun _ => 1) h y +
      p.γ₁ * quarantinedProfile p (fun _ => 1) h y) * exp (-(μ * y))) (Ioi 0) :=
    IntegrableOn.congr_fun ((hEi.const_mul p.μ₁).add (hQi.const_mul p.γ₁))
      (fun y _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hii := hI.1.2 hfi
  have hfv : ∫ y in Ioi 0, (p.μ₁ * exposedProfile p (fun _ => 1) h y +
      p.γ₁ * quarantinedProfile p (fun _ => 1) h y) * exp (-(μ * y)) =
      p.μ₁ * (1 / ((μ + h) * (μ + (p.μ₁ + p.q₁)))) +
        p.γ₁ * (p.q₁ / ((μ + h) * (μ + (p.μ₁ + p.q₁)) * (μ + (p.γ₁ + p.γ₂)))) := by
    rw [← hEv, ← hQv, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hEi.const_mul _) (hQi.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  refine ⟨IntegrableOn.congr_fun (hii.const_mul (κ * μ)) (fun b _ => by
    simp only [infectiousProfile]; ring) measurableSet_Ioi, ?_⟩
  have hF : reproductionFunctional p (fun a => μ * exp (-(μ * a))) (fun _ => 1) (fun _ => κ) h =
      κ * μ * ∫ z in Ioi 0, exp (-(μ * z)) * ∫ y in 0..z, (p.μ₁ *
        exposedProfile p (fun _ => 1) h y + p.γ₁ * quarantinedProfile p (fun _ => 1) h y) *
          exp (p.γ * (y - z)) := by
    rw [reproductionFunctional, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun b => by
      simp only [infectiousProfile]; ring)
  rw [hF, hI.2, hfv]
  have h1 : μ + h ≠ 0 := by linarith
  have h2 : μ + (p.μ₁ + p.q₁) ≠ 0 := by linarith
  have h3 : μ + (p.γ₁ + p.γ₂) ≠ 0 := by linarith
  have h4 : μ + p.γ ≠ 0 := by linarith
  have h2' : μ + p.μ₁ + p.q₁ ≠ 0 := by linarith
  have h3' : μ + p.γ₁ + p.γ₂ ≠ 0 := by linarith
  field_simp
  ring

end Domains.Biology.Epidemiology.AgeStructuredSEQIR
