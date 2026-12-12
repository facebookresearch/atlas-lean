/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Domains.Biology.Epidemiology.NextGenerationMatrix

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

* `FrozenParameters`: the data of the model with its parameters frozen at `t⁰` — the
  transmission rates `βₕ` and `βₘ`, the symptomatic fraction `f`, the recovery rates `κₐ`, `κₛ`
  and `κ_H`, the hospitalisation rate `δ`, the vaccination rate `α` and the relative
  susceptibility `σ` of vaccinees, the disease death rate `μ_H`, the host age density `p⁰`,
  and the mosquito population `Nₘ⁰` and recruitment `Λₘ`. The disease-free profiles
  `s⁰ = e^{-∫₀^· α}` and `v⁰ = 1 - s⁰` are not data: they are determined by `α`.
* `survival P η ζ`: the infectious-period kernel `F(η, ζ)`.
* `lotkaFunction P λ`: the characteristic function `L(λ)`.
* `basicEffectiveReproductionNumber P = L(0)`.
* `State` and `IsSolution`: a state of the rescaled system — the six host age profiles and the
  two mosquito proportions — and the system itself, each host equation read along its
  characteristic `τ ↦ (t + τ, ζ + τ)`, with the mosquito equations and the boundary conditions
  at age `0`.
* `diseaseFreeState`: the disease-free equilibrium `E⁰ = (s⁰, 1 - s⁰, 0, 0, 0, 0, 1, 0)` with
  `s⁰(ζ) = e^{-∫₀^ζ α}`.
* `IsBiological`: the states the source's model has — measurable age profiles in `[0, 1]`
  summing to `1`, and mosquito proportions in `[0, 1]` summing to `1`.
* `stateDist`, `IsLyapunovStable`, `IsLocallyAttracting`, `IsUnstable`: the `L¹` distance
  between two states at a time, weighted by the age density, and the stability notions it
  defines, quantified over biological solutions.
* `ageIndependentF`, `ageIndependentV`, `ageIndependentSquare`: the next-generation matrices of
  the age-independent model with constant parameters and no vaccination, and the quantity
  under the square root of its reproduction number.

## Main results

* `basicEffectiveReproductionNumber_eq`: `L(0)` is the closed form the page displays, with the
  mean mosquito lifetime `Nₘ⁰ / Λₘ` in front and no exponential factor.
* `diseaseFreeState_add_eq_one`: the susceptible and vaccinated profiles of `E⁰` sum to `1`.
* `isSolution_diseaseFreeState`: under the standing assumptions `E⁰` is a solution of the
  system, so the stability statements about it are not vacuous.

The stability of `E⁰`, Lemma 6.1 on the next-generation number and the analytic properties of
the characteristic function are stated in
`WantedExt.Biology.Epidemiology.AgeStructuredDengueLotkaWanted`.

## References

* I. Ul Haq and S. Richard, "Age-structured model of dengue transmission dynamics with
  time-varying parameters, and its application to Brazil", arXiv:2511.16179v1 (2025),
  <https://doi.org/10.48550/arXiv.2511.16179>, Sections 2–4 (the model, its rescaling and the
  disease-free state), Section 5 (the Lotka equation, its characteristic function and the
  basic effective reproduction number `R⁰_eff`), Section 6.2 (Lemma 6.1, the comparison with
  the next-generation matrix) and Section 7 (Theorem 7.1, the stability of the disease-free
  state). Published as *Nonlinear
  Science* 7 (2026), article 100133, <https://doi.org/10.1016/j.nls.2026.100133>; the locators
  are those of the arXiv version (its Lemma 6.1 in Section 6.2, its Theorem 7.1 in Section 7).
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
  /-- Vaccination rate of susceptible hosts, by age. -/
  α : ℝ → ℝ
  /-- Recovery rate of hospitalised hosts, by age. -/
  κH : ℝ → ℝ
  /-- Disease death rate of hospitalised hosts, by age. -/
  μH : ℝ → ℝ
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

/-- **Susceptible profile of the disease-free state**, `s⁰(η) = e^{-∫₀^η α}`: with a fixed
vaccination strategy and no infection, susceptibles are vaccinated away at rate `α`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 4, the disease-free
profiles. -/
noncomputable def diseaseFreeSusceptible (η : ℝ) : ℝ := exp (-∫ ξ in (0 : ℝ)..η, P.α ξ)

/-- **Vaccinated profile of the disease-free state**, `v⁰ = 1 - s⁰`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 4. -/
noncomputable def diseaseFreeVaccinated (η : ℝ) : ℝ := 1 - P.diseaseFreeSusceptible η

/-- **Effective susceptibility of a host of age `η`**, `s⁰(η) + σ(η) v⁰(η)`: susceptible hosts
count fully and vaccinated hosts with their relative susceptibility, with `s⁰` and `v⁰` the
disease-free profiles determined by the vaccination rate `α`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 5. -/
noncomputable def susceptibility (η : ℝ) : ℝ :=
  P.diseaseFreeSusceptible η + P.σ η * P.diseaseFreeVaccinated η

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
  /-- Every rate is continuous in the age (Assumption 2.1 of the source). -/
  continuous_rates : Continuous P.βh ∧ Continuous P.βm ∧ Continuous P.f ∧ Continuous P.κa ∧
    Continuous P.κs ∧ Continuous P.κH ∧ Continuous P.δ ∧ Continuous P.σ ∧ Continuous P.μH ∧
    Continuous P.α
  /-- Every rate is bounded (Assumption 2.1 of the source). -/
  bounded_rates : ∃ M : ℝ, ∀ ζ : ℝ, 0 ≤ ζ →
    P.βh ζ ≤ M ∧ P.βm ζ ≤ M ∧ P.κa ζ ≤ M ∧ P.κs ζ ≤ M ∧ P.κH ζ ≤ M ∧ P.δ ζ ≤ M ∧
      P.μH ζ ≤ M ∧ P.α ζ ≤ M
  /-- The vaccination rate, the relative susceptibility and the disease death rate are
  nonnegative. -/
  vaccination_nonneg : ∀ ζ : ℝ, 0 ≤ ζ → 0 ≤ P.α ζ ∧ 0 ≤ P.σ ζ ∧ 0 ≤ P.μH ζ ∧ 0 ≤ P.κH ζ
  /-- The age density is a probability density on `(0, ∞)`, positive there. -/
  density : IntegrableOn P.p₀ (Ioi 0) ∧ (∫ ζ in Ioi (0 : ℝ), P.p₀ ζ) = 1 ∧
    ∀ ζ : ℝ, 0 < ζ → 0 < P.p₀ ζ

/-- **The quantity under the square root of the age-independent next-generation number.** With
constant parameters, no age structure and no vaccination in the infected block, the
next-generation matrix of the host–vector ODE model has the eigenvalues `0` and `±√Q` with

`Q = βₘ βₕ Sₘ⁰ S⁰ / (μₘ Nₘ⁰ Nₕ⁰) (f / (κₛ + δ + μₕ) + (1 - f) / (κₐ + μₕ))`,

the product of the host-to-vector and vector-to-host generations.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6.2 (the next-generation
matrix of the age-independent model). -/
noncomputable def ageIndependentSquare (βm βh Sm S μm Nm Nh f κa κs δ μh : ℝ) : ℝ :=
  βm * βh * Sm * S / (μm * Nm * Nh) * (f / (κs + δ + μh) + (1 - f) / (κa + μh))

/-- **New-infection matrix of the age-independent model at the disease-free equilibrium**, in
the order `I_a, I_s, I_m`: new host infections come from infected mosquitoes, split by the
symptomatic fraction, and new mosquito infections from both infected host classes.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6.2, the matrix `F` of
Lemma 6.1. -/
noncomputable def ageIndependentF (βm βh Sm S Nm Nh f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, (1 - f) * βh * S / Nm;
     0, 0, f * βh * S / Nm;
     βm * Sm / Nh, βm * Sm / Nh, 0]

/-- **Transition matrix of the age-independent model at the disease-free equilibrium**, in the
order `I_a, I_s, I_m`: asymptomatic hosts leave at `κₐ + μₕ`, symptomatic hosts at
`κₛ + δ + μₕ`, and mosquitoes at `μₘ`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 6.2, the matrix `V` of
Lemma 6.1. -/
noncomputable def ageIndependentV (μm κa κs δ μh : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![κa + μh, 0, 0;
     0, κs + δ + μh, 0;
     0, 0, μm]

/-- **A state of the rescaled system**: the six host age profiles `s, v, i_a, i_s, h, r`, each
a function of time and age, and the susceptible and infected mosquito proportions.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 3, the rescaled system. -/
structure State where
  /-- Susceptible proportion of the hosts of each age. -/
  s : ℝ → ℝ → ℝ
  /-- Vaccinated proportion. -/
  v : ℝ → ℝ → ℝ
  /-- Asymptomatic infectious proportion. -/
  ia : ℝ → ℝ → ℝ
  /-- Symptomatic infectious proportion. -/
  is : ℝ → ℝ → ℝ
  /-- Hospitalised proportion. -/
  hosp : ℝ → ℝ → ℝ
  /-- Recovered proportion. -/
  recov : ℝ → ℝ → ℝ
  /-- Susceptible proportion of the mosquitoes. -/
  sm : ℝ → ℝ
  /-- Infected proportion of the mosquitoes. -/
  im : ℝ → ℝ

/-- **The rescaling correction** `g = -μ_H h`: the loss of total population to disease deaths,
which enters every proportion equation of the rescaled system.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 3, the definition of `g`
below the rescaled system. -/
noncomputable def correction (P : FrozenParameters) (S : State) (t ζ : ℝ) : ℝ :=
  -(P.μH ζ * S.hosp t ζ)

/-- **Force of infection on the mosquitoes**, `∫₀^∞ βₘ(ζ) p⁰(ζ) (i_s + i_a)(t, ζ) dζ`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 3, the mosquito equations
of the rescaled system. -/
noncomputable def vectorForce (P : FrozenParameters) (S : State) (t : ℝ) : ℝ :=
  ∫ ζ in Ioi (0 : ℝ), P.βm ζ * P.p₀ ζ * (S.is t ζ + S.ia t ζ)

/-- **A solution of the rescaled system with the parameters frozen at `t⁰`.** Each host
equation is read along its characteristic `τ ↦ (t + τ, ζ + τ)`, on which `∂_t + ∂_ζ` is an
ordinary derivative; the mosquito proportions solve their two ordinary differential equations;
and the boundary conditions at age `0` say that newborns are susceptible.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 3, the rescaled system and
its boundary conditions. -/
def IsSolution (P : FrozenParameters) (t₀ : ℝ) (S : State) : Prop :=
  (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), HasDerivAt (fun τ : ℝ => S.s (t + τ) (ζ + τ))
      (-(P.βh ζ * S.im t + P.α ζ) * S.s t ζ - correction P S t ζ * S.s t ζ) 0) ∧
    (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), HasDerivAt (fun τ : ℝ => S.v (t + τ) (ζ + τ))
      (P.α ζ * S.s t ζ - P.σ ζ * P.βh ζ * S.im t * S.v t ζ -
        correction P S t ζ * S.v t ζ) 0) ∧
    (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), HasDerivAt (fun τ : ℝ => S.ia (t + τ) (ζ + τ))
      ((1 - P.f ζ) * P.βh ζ * S.im t * (S.s t ζ + P.σ ζ * S.v t ζ) -
        (P.κa ζ + correction P S t ζ) * S.ia t ζ) 0) ∧
    (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), HasDerivAt (fun τ : ℝ => S.is (t + τ) (ζ + τ))
      (P.f ζ * P.βh ζ * S.im t * (S.s t ζ + P.σ ζ * S.v t ζ) -
        (P.κs ζ + P.δ ζ + correction P S t ζ) * S.is t ζ) 0) ∧
    (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), HasDerivAt (fun τ : ℝ => S.hosp (t + τ) (ζ + τ))
      (P.δ ζ * S.is t ζ - (P.κH ζ + P.μH ζ + correction P S t ζ) * S.hosp t ζ) 0) ∧
    (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), HasDerivAt (fun τ : ℝ => S.recov (t + τ) (ζ + τ))
      (P.κa ζ * S.ia t ζ + P.κs ζ * S.is t ζ + P.κH ζ * S.hosp t ζ -
        correction P S t ζ * S.recov t ζ) 0) ∧
    (∀ t ≥ t₀, HasDerivAt S.sm
      (P.Λm / P.Nm * (1 - S.sm t) - S.sm t * vectorForce P S t) t) ∧
    (∀ t ≥ t₀, HasDerivAt S.im
      (S.sm t * vectorForce P S t - S.im t * (P.Λm / P.Nm)) t) ∧
    (∀ t ≥ t₀, S.s t 0 = 1 ∧ S.v t 0 = 0 ∧ S.ia t 0 = 0 ∧ S.is t 0 = 0 ∧
      S.hosp t 0 = 0 ∧ S.recov t 0 = 0)

/-- **The disease-free equilibrium** `E⁰ = (s⁰, 1 - s⁰, 0, 0, 0, 0, 1, 0)` with
`s⁰(ζ) = e^{-∫₀^ζ α}`: with a fixed vaccination strategy and no infection, susceptibles are
vaccinated away at rate `α` and every mosquito is susceptible.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 4, the disease-free
equilibrium. -/
noncomputable def diseaseFreeState (P : FrozenParameters) : State where
  s := fun _ ζ => P.diseaseFreeSusceptible ζ
  v := fun _ ζ => P.diseaseFreeVaccinated ζ
  ia := fun _ _ => 0
  is := fun _ _ => 0
  hosp := fun _ _ => 0
  recov := fun _ _ => 0
  sm := fun _ => 1
  im := fun _ => 0

/-- **The disease-free state is a solution.** Under the standing assumptions, `E⁰` solves the
rescaled system with its boundary conditions, so the stability statements about it are not
vacuous.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 4 (the disease-free
equilibrium of the rescaled system). -/
theorem isSolution_diseaseFreeState {P : FrozenParameters} (hP : IsAdmissible P) (t₀ : ℝ) :
    IsSolution P t₀ (diseaseFreeState P) := by
  have hαc : Continuous P.α := hP.continuous_rates.2.2.2.2.2.2.2.2.2
  have hA : ∀ y : ℝ, HasDerivAt (fun x : ℝ => ∫ ξ in (0 : ℝ)..x, P.α ξ) (P.α y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hαc.intervalIntegrable 0 y)
      (hαc.stronglyMeasurableAtFilter _ _) hαc.continuousAt
  have hshift : ∀ ζ : ℝ, HasDerivAt (fun τ : ℝ => ζ + τ) 1 0 := fun ζ =>
    HasDerivAt.const_add ζ (hasDerivAt_id (0 : ℝ))
  have hs : ∀ ζ : ℝ, HasDerivAt (fun τ : ℝ => P.diseaseFreeSusceptible (ζ + τ))
      (-(P.α ζ) * P.diseaseFreeSusceptible ζ) 0 := by
    intro ζ
    have hc : HasDerivAt (fun τ : ℝ => ∫ ξ in (0 : ℝ)..(ζ + τ), P.α ξ) (P.α (ζ + 0) * 1) 0 :=
      (hA (ζ + 0)).comp 0 (hshift ζ)
    have hn : HasDerivAt (fun τ : ℝ => -∫ ξ in (0 : ℝ)..(ζ + τ), P.α ξ)
        (-(P.α (ζ + 0) * 1)) 0 := HasDerivAt.neg hc
    have he : HasDerivAt (fun τ : ℝ => exp (-∫ ξ in (0 : ℝ)..(ζ + τ), P.α ξ))
        (exp (-∫ ξ in (0 : ℝ)..(ζ + 0), P.α ξ) * -(P.α (ζ + 0) * 1)) 0 := HasDerivAt.exp hn
    simpa [FrozenParameters.diseaseFreeSusceptible, mul_comm] using he
  have hv : ∀ ζ : ℝ, HasDerivAt (fun τ : ℝ => P.diseaseFreeVaccinated (ζ + τ))
      (P.α ζ * P.diseaseFreeSusceptible ζ) 0 := by
    intro ζ
    have h : HasDerivAt (fun τ : ℝ => 1 - P.diseaseFreeSusceptible (ζ + τ))
        (-(-(P.α ζ) * P.diseaseFreeSusceptible ζ)) 0 := HasDerivAt.const_sub 1 (hs ζ)
    simpa [FrozenParameters.diseaseFreeVaccinated] using h
  have hforce : ∀ t : ℝ, vectorForce P (diseaseFreeState P) t = 0 := by
    intro t; simp [vectorForce, diseaseFreeState]
  refine ⟨fun t _ ζ _ => ?_, fun t _ ζ _ => ?_, fun t _ ζ _ => ?_, fun t _ ζ _ => ?_,
    fun t _ ζ _ => ?_, fun t _ ζ _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · simpa [diseaseFreeState, correction] using hs ζ
  · simpa [diseaseFreeState, correction] using hv ζ
  · simpa [diseaseFreeState, correction] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [diseaseFreeState, correction] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [diseaseFreeState, correction] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [diseaseFreeState, correction] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · rw [hforce t]
    simpa [diseaseFreeState] using hasDerivAt_const t (1 : ℝ)
  · rw [hforce t]
    simpa [diseaseFreeState] using hasDerivAt_const t (0 : ℝ)
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
      simp [diseaseFreeState, FrozenParameters.diseaseFreeSusceptible,
        FrozenParameters.diseaseFreeVaccinated]

/-- **At the disease-free equilibrium every host is susceptible or vaccinated.**

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 4 (the disease-free
profiles `s⁰` and `v⁰ = 1 - s⁰`). -/
theorem diseaseFreeState_add_eq_one (P : FrozenParameters) (t ζ : ℝ) :
    (diseaseFreeState P).s t ζ + (diseaseFreeState P).v t ζ = 1 := by
  simp [diseaseFreeState, FrozenParameters.diseaseFreeVaccinated]

/-- **Distance between two states at a time `t`**: the `L¹` distance of the host age profiles,
weighted by the age density `p⁰`, plus the distance of the two mosquito proportions.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 7 (the stability of `E⁰`
is in the age profiles and the mosquito proportions); the choice of the `L¹` norm is made
here. -/
noncomputable def stateDist (P : FrozenParameters) (S T : State) (t : ℝ) : ℝ :=
  (∫ ζ in Ioi (0 : ℝ), P.p₀ ζ * (|S.s t ζ - T.s t ζ| + |S.v t ζ - T.v t ζ| +
      |S.ia t ζ - T.ia t ζ| + |S.is t ζ - T.is t ζ| + |S.hosp t ζ - T.hosp t ζ| +
      |S.recov t ζ - T.recov t ζ|)) + |S.sm t - T.sm t| + |S.im t - T.im t|

/-- **A biological state**: on `[t₀, ∞)` every age profile is measurable with values in
`[0, 1]` and the six of them sum to `1` at every age, and the two mosquito proportions lie in
`[0, 1]` and sum to `1`. The source's states are proportions, so only these are solutions of
its model.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 3 (the rescaled
variables are proportions of the age class and of the mosquito population). -/
def IsBiological (t₀ : ℝ) (S : State) : Prop :=
  (∀ t ≥ t₀, Measurable (S.s t) ∧ Measurable (S.v t) ∧ Measurable (S.ia t) ∧
      Measurable (S.is t) ∧ Measurable (S.hosp t) ∧ Measurable (S.recov t)) ∧
    (∀ t ≥ t₀, ∀ ζ ≥ (0 : ℝ), S.s t ζ ∈ Icc (0 : ℝ) 1 ∧ S.v t ζ ∈ Icc (0 : ℝ) 1 ∧
      S.ia t ζ ∈ Icc (0 : ℝ) 1 ∧ S.is t ζ ∈ Icc (0 : ℝ) 1 ∧ S.hosp t ζ ∈ Icc (0 : ℝ) 1 ∧
      S.recov t ζ ∈ Icc (0 : ℝ) 1 ∧
      S.s t ζ + S.v t ζ + S.ia t ζ + S.is t ζ + S.hosp t ζ + S.recov t ζ = 1) ∧
    ∀ t ≥ t₀, S.sm t ∈ Icc (0 : ℝ) 1 ∧ S.im t ∈ Icc (0 : ℝ) 1 ∧ S.sm t + S.im t = 1

/-- **Lyapunov stability of the disease-free equilibrium**: solutions that start close to `E⁰`
at `t⁰` stay close for all later times.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 7, Theorem 7.1 (local
asymptotic stability); the `ε`–`δ` form is the standard one. -/
def IsLyapunovStable (P : FrozenParameters) (t₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ S : State, IsSolution P t₀ S → IsBiological t₀ S →
    stateDist P S (diseaseFreeState P) t₀ < δ →
      ∀ t ≥ t₀, stateDist P S (diseaseFreeState P) t < ε

/-- **Local attraction to the disease-free equilibrium**: solutions that start close enough to
`E⁰` converge to it.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 7, Theorem 7.1. -/
def IsLocallyAttracting (P : FrozenParameters) (t₀ : ℝ) : Prop :=
  ∃ δ > 0, ∀ S : State, IsSolution P t₀ S → IsBiological t₀ S →
    stateDist P S (diseaseFreeState P) t₀ < δ →
    Filter.Tendsto (fun t => stateDist P S (diseaseFreeState P) t) Filter.atTop (nhds 0)

/-- **Instability of the disease-free equilibrium**: some distance `ε` is left by solutions
starting arbitrarily close to `E⁰`.

Source: I. Ul Haq and S. Richard, arXiv:2511.16179v1 (2025), Section 7, Theorem 7.1
(instability). -/
def IsUnstable (P : FrozenParameters) (t₀ : ℝ) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ S : State, IsSolution P t₀ S ∧ IsBiological t₀ S ∧
    stateDist P S (diseaseFreeState P) t₀ < δ ∧
      ∃ t ≥ t₀, ε ≤ stateDist P S (diseaseFreeState P) t

end Domains.Biology.Epidemiology.AgeStructuredDengueLotka
