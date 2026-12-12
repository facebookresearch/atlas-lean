/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The basic effective reproduction number of an age-structured dengue model

I. Ul Haq and S. Richard model dengue in a host population structured by age `ζ` with
time-varying parameters, a vaccinated class and a mosquito population. Linearising at the
disease-free state, with the parameters frozen at a time `t⁰` and the infected mosquito
fraction proportional to `e^{λ(t - t⁰)}`, turns the system into the Lotka characteristic
equation `L(λ) = 1`, where

`L(λ) = Nₘ⁰ / (λ Nₘ⁰ + Λₘ) ∫₀^∞ βₘ(ζ) p⁰(ζ) ∫₀^ζ βₕ(η) (s⁰(η) + σ(η) v⁰(η)) F(η, ζ)
          e^{-λ(ζ - η)} dη dζ`

and `F(η, ζ)` is the probability that a host infected at age `η` is still infectious at age
`ζ`. The basic effective reproduction number is `L(0)`.

## Main definitions

* `FrozenParameters`: the data of the linearised problem at `t⁰` — the transmission rates `βₕ`
  and `βₘ`, the symptomatic fraction `f`, the recovery rates `κₐ`, `κₛ` and the hospitalisation
  rate `δ`, the relative susceptibility `σ` of vaccinees, the disease-free profiles `s⁰`, `v⁰`
  and the host age density `p⁰`, and the mosquito population `Nₘ⁰` and recruitment `Λₘ`.
* `survival P η ζ`: the infectious-period kernel `F(η, ζ)`.
* `lotkaFunction P λ`: the characteristic function `L(λ)`.
* `basicEffectiveReproductionNumber P = L(0)`.
* `ageIndependentSquare`: the quantity under the square root of the next-generation number of
  the age-independent model with constant parameters and no vaccination.

## Main results

* `lotkaFunction_zero`: `L(0)` is the closed form the page displays, with the mean mosquito
  lifetime `Nₘ⁰ / Λₘ` in front and no exponential factor.
* `sqrt_lt_one_iff_lt_one`, `sqrt_eq_one_iff_eq_one`, `one_lt_sqrt_iff_one_lt`: a nonnegative
  quantity and its square root cross `1` together, so the next-generation number, which is the
  square root of the product of the two generations, and the Lotka number, which is the
  product itself, give the same threshold at `1` and differ away from it.

The characteristic equation's analytic properties and the stability of the disease-free state
are stated in `WantedExt.Biology.Epidemiology.AgeStructuredDengueLotkaWanted`.

## References

* I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
  time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
  <https://doi.org/10.48550/arXiv.2511.16179>, Sections 2–4 (the model, its rescaling and the
  disease-free state), Section 5 (the Lotka equation, its characteristic function and the
  basic effective reproduction number), Section 6 (the comparison with the next-generation
  matrix) and Section 7 (the stability of the disease-free state). Published as *Nonlinear
  Science* 7 (2026), article 100133, <https://doi.org/10.1016/j.nls.2026.100133>; the locators
  are those of the arXiv version.
-/

open MeasureTheory Real Set

@[expose] public section

namespace Domains.Biology.Epidemiology.AgeStructuredDengueLotka

/-- **The data of the linearised age-structured dengue model at a frozen time `t⁰`.** Every
rate is a function of the host age; the mosquito population `Nm` and recruitment `Λm` are the
values at `t⁰`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Sections 2–5. -/
structure FrozenParameters where
  /-- Mosquito-to-host transmission rate, by host age. -/
  βh : ℝ → ℝ
  /-- Host-to-mosquito transmission rate, by host age. -/
  βm : ℝ → ℝ
  /-- Fraction of infections that become symptomatic, by age of infection. -/
  f : ℝ → ℝ
  /-- Recovery rate of asymptomatic hosts, by age. -/
  κa : ℝ → ℝ
  /-- Recovery rate of symptomatic hosts, by age. -/
  κs : ℝ → ℝ
  /-- Hospitalisation rate of symptomatic hosts, by age. -/
  δ : ℝ → ℝ
  /-- Relative susceptibility of vaccinated hosts, by age. -/
  σ : ℝ → ℝ
  /-- Susceptible proportion of the disease-free age profile. -/
  s₀ : ℝ → ℝ
  /-- Vaccinated proportion of the disease-free age profile. -/
  v₀ : ℝ → ℝ
  /-- Host age density at the disease-free state. -/
  p₀ : ℝ → ℝ
  /-- Mosquito population at `t⁰`. -/
  Nm : ℝ
  /-- Mosquito recruitment at `t⁰`. -/
  Λm : ℝ

namespace FrozenParameters

variable (P : FrozenParameters)

/-- **Infectious-period kernel** `F(η, ζ)`: the probability that a host infected at age `η` is
still infectious at age `ζ ≥ η`, asymptomatic with probability `1 - f(η)` and symptomatic with
probability `f(η)`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 5 (the kernel `F`). -/
noncomputable def survival (η ζ : ℝ) : ℝ :=
  (1 - P.f η) * exp (-∫ ξ in η..ζ, P.κa ξ) +
    P.f η * exp (-∫ ξ in η..ζ, (P.κs ξ + P.δ ξ))

/-- **Effective susceptibility of a host of age `η`**, `s⁰(η) + σ(η) v⁰(η)`: susceptible hosts
count fully and vaccinated hosts with their relative susceptibility.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 5. -/
noncomputable def susceptibility (η : ℝ) : ℝ := P.s₀ η + P.σ η * P.v₀ η

/-- **Lotka characteristic function** `L(λ)` of the linearised model: the host-to-mosquito and
mosquito-to-host generations composed, with the generation times discounted at rate `λ` and the
mosquito factor `Nₘ⁰ / (λ Nₘ⁰ + Λₘ)`. The characteristic equation of the linearisation is
`L(λ) = 1`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 5, the function `L`. -/
noncomputable def lotkaFunction (lam : ℝ) : ℝ :=
  P.Nm / (lam * P.Nm + P.Λm) *
    ∫ ζ in Ioi (0 : ℝ), P.βm ζ * P.p₀ ζ *
      ∫ η in (0 : ℝ)..ζ, P.βh η * P.susceptibility η * P.survival η ζ * exp (-(lam * (ζ - η)))

/-- **Basic effective reproduction number** `R = L(0)`: the number of new host infections one
infected host causes through the mosquito population at the disease-free state, with
vaccination in force.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 5. -/
noncomputable def basicEffectiveReproductionNumber : ℝ := P.lotkaFunction 0

/-- **The closed form of the basic effective reproduction number.** At `λ = 0` the mosquito
factor is the mean mosquito lifetime `Nₘ⁰ / Λₘ` and the discount disappears.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 5 (the displayed
expression of the basic effective reproduction number). -/
theorem basicEffectiveReproductionNumber_eq :
    P.basicEffectiveReproductionNumber =
      P.Nm / P.Λm *
        ∫ ζ in Ioi (0 : ℝ), P.βm ζ * P.p₀ ζ *
          ∫ η in (0 : ℝ)..ζ, P.βh η * P.susceptibility η * P.survival η ζ := by
  simp [basicEffectiveReproductionNumber, lotkaFunction]

end FrozenParameters

/-- **Admissible data for the Lotka equation.** The mosquito population and recruitment are
positive, the rates and profiles are nonnegative, the symptomatic fraction is a probability,
the outer integrand of `L` is integrable for every `λ` above `-Λₘ / Nₘ⁰`, and the basic
effective reproduction number is positive.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Sections 2–5 (the standing
assumptions on the parameters) and Section 7 (the properties of `L` its proof uses). -/
structure IsAdmissible (P : FrozenParameters) : Prop where
  /-- The mosquito population at `t⁰` is positive. -/
  mosquitoes_pos : 0 < P.Nm
  /-- The mosquito recruitment at `t⁰` is positive. -/
  recruitment_pos : 0 < P.Λm
  /-- The transmission rates and the age density are nonnegative. -/
  rates_nonneg : ∀ ζ : ℝ, 0 ≤ ζ → 0 ≤ P.βm ζ ∧ 0 ≤ P.βh ζ ∧ 0 ≤ P.p₀ ζ
  /-- The effective susceptibility is nonnegative. -/
  susceptibility_nonneg : ∀ η : ℝ, 0 ≤ η → 0 ≤ P.susceptibility η
  /-- The symptomatic fraction is a probability. -/
  symptomatic_mem : ∀ η : ℝ, 0 ≤ η → P.f η ∈ Icc (0 : ℝ) 1
  /-- The recovery and hospitalisation rates are nonnegative. -/
  recovery_nonneg : ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ P.κa ξ ∧ 0 ≤ P.κs ξ ∧ 0 ≤ P.δ ξ
  /-- The outer integrand of `L` is integrable above the pole `-Λₘ / Nₘ⁰`. -/
  integrable : ∀ lam : ℝ, -(P.Λm / P.Nm) < lam →
    IntegrableOn (fun ζ : ℝ => P.βm ζ * P.p₀ ζ *
      ∫ η in (0 : ℝ)..ζ, P.βh η * P.susceptibility η * P.survival η ζ *
        exp (-(lam * (ζ - η)))) (Ioi 0)
  /-- The basic effective reproduction number is positive. -/
  reproduction_pos : 0 < P.basicEffectiveReproductionNumber

/-- **The quantity under the square root of the age-independent next-generation number.** With
constant parameters, no age structure and no vaccination in the infected block, the
next-generation matrix of the host–vector ODE model has the eigenvalues `0` and `±√Q` with

`Q = βₘ βₕ Sₘ⁰ S⁰ / (μₘ Nₘ⁰ Nₕ⁰) (f / (κₛ + δ + μₕ) + (1 - f) / (κₐ + μₕ))`,

the product of the host-to-vector and vector-to-host generations.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6.2 (the next-generation
matrix of the age-independent model). -/
noncomputable def ageIndependentSquare (βm βh Sm S μm Nm Nh f κa κs δ μh : ℝ) : ℝ :=
  βm * βh * Sm * S / (μm * Nm * Nh) * (f / (κs + δ + μh) + (1 - f) / (κa + μh))

/-- **The two thresholds agree below `1`.** For `0 ≤ Q`, the next-generation number `√Q` is
below `1` exactly when the Lotka number `Q`, the product of the two generations, is.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6 (the comparison of the
two reproduction numbers). -/
theorem sqrt_lt_one_iff_lt_one {Q : ℝ} (hQ : 0 ≤ Q) : √Q < 1 ↔ Q < 1 := by
  rw [show (1 : ℝ) = √1 by simp, Real.sqrt_lt_sqrt_iff hQ, Real.sqrt_one]

/-- **The two thresholds agree at `1`.**

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6. -/
theorem sqrt_eq_one_iff_eq_one {Q : ℝ} (hQ : 0 ≤ Q) : √Q = 1 ↔ Q = 1 := by
  constructor
  · intro h
    have := congrArg (· ^ 2) h
    simpa [Real.sq_sqrt hQ] using this
  · rintro rfl
    simp

/-- **The two thresholds agree above `1`.**

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6. -/
theorem one_lt_sqrt_iff_one_lt {Q : ℝ} (hQ : 0 ≤ Q) : 1 < √Q ↔ 1 < Q := by
  constructor
  · intro h
    nlinarith [Real.sq_sqrt hQ, Real.sqrt_nonneg Q]
  · intro h
    nlinarith [Real.sq_sqrt hQ, Real.sqrt_nonneg Q]

end Domains.Biology.Epidemiology.AgeStructuredDengueLotka
