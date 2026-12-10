/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CumulativeHazardPrevalence
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.Reliability.HazardRate

/-!
# Recent infection and reinfection under partial protection

In the cumulative hazard model of `Domains.Biology.Epidemiology.CumulativeHazardPrevalence`, a
person of age `a` at time `T`, born at `T - a`, is first infected at a time `τ` with the hazard
`λ` of infection from birth, infection is lifelong, and the probability of having ever been
infected at age `a` and time `T` is `P(a, T) = probEverInfected λ a T = 1 - exp (-H(T - a, T))`,
with `H(s, t) = ∫ u in s..t, λ u`. Houben and Dodd (2016) use a look-back window of `w = 2` years
to estimate the fraction of people infected for the first time within the window, and the fraction
infected or reinfected within it when a previous infection protects against reinfection; assuming
no transmission after `T` and a constant remote activation rate, they estimate the disease
incidence that the pool of latent infections produces later.

Here a previously infected person is reinfected within the window `[T - w, T]` at the hazard
`(1 - ρ) λ`, where `ρ ∈ [0, 1]` is the protection against reinfection: the first such event after
`T - w` comes at a time `σ`, independent of `τ`. After `T` nobody is infected any more, and a
person infected by `T` develops disease at a time `X`, independent of `τ`, with the constant
hazard `κ` from `T`; until then they are in the latent pool.

## Main results

* `recent_infection_and_reinfection`: the probabilities of a first infection and of an infection
  or reinfection within the window, the bounds between them, and the disease incidence that the
  latent pool produces after `T`.

## References

* R. M. G. J. Houben and P. J. Dodd, *The global burden of latent tuberculosis infection: a
  re-estimation using mathematical modelling*, PLoS Medicine 13(10) (2016) e1002152,
  <https://doi.org/10.1371/journal.pmed.1002152>: Methods; Results, "Current Burden of LTBI and
  End TB Strategy Targets"; and S1 Text, Methods, p. 10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.CumulativeHazardPrevalence

namespace Domains.Biology.Epidemiology.RecentInfectionReinfection

/-- **Recent infection and reinfection under partial protection.** Let `λ = hazard` be a
nonnegative, locally integrable hazard of infection, `H(s, t) = ∫ u in s..t, λ u`, and
`P(a, T) = probEverInfected λ a T = 1 - exp (-H(T - a, T))`. Let `0 < w ≤ a`, `ρ ∈ [0, 1]` and
`κ` be real, and let `τ`, `σ` and `X` be measurable real random variables under a probability
measure `μ`, with `τ` independent of `σ` and of `X`, such that:

* `τ`, the time of first infection of a person of age `a` at time `T`, has the hazard `λ` from
  birth: `μ(τ ≤ t) = ∫ u in T - a..t, λ u * μ(τ > u)` for `t ∈ [T - a, T]`;
* `σ`, the time of the first reinfection after `T - w`, has the hazard `(1 - ρ) λ` on the window:
  `μ(σ ≤ t) = ∫ u in T - w..t, (1 - ρ) λ u * μ(σ > u)` for `t ∈ [T - w, T]`;
* `X`, the time at which a person infected by `T` develops disease, has the constant hazard `κ`
  from `T`: `μ(X ≤ t) = ∫ u in T..t, κ * μ(X > u)` for `t ≥ T`.

Write `P_first = μ(T - w < τ ≤ T)` for the probability of a first infection within the last `w`
years, and `P_recent = μ(T - w < τ ≤ T or (τ ≤ T - w and σ ≤ T))` for the probability of an
infection or a reinfection within them. Then, where `P(w, T) = 1 - exp (-H(T - w, T))` and
`1 - P(a - w, T - w) = exp (-H(T - a, T - w))` by the definition of `P`:

1. `P_first = (1 - P(a - w, T - w)) P(w, T)`;
2. `P_recent = P_first + P(a - w, T - w) (1 - exp (-(1 - ρ) H(T - w, T)))`;
3. `P_first ≤ P_recent ≤ P(w, T)`, with `P_recent = P_first` when `ρ = 1` and
   `P_recent = P(w, T)` when `ρ = 0`;
4. with no infection after `T`, the latent pool at a time `t > T` is the event that `τ ≤ T` and
   `X > t`, and the disease incidence it produces at `t`, the derivative at `t` of
   `s ↦ μ(τ ≤ T and X ≤ s)`, is `κ μ(τ ≤ T and X > t)`.

The source's version: Houben and Dodd compute, for `w = 2` years, the probability of a first
infection within the window from the cumulative hazard up to `T - w`, the fraction who escaped
infection until then, and from `T - w` to `T`, the fraction of these then infected (Methods), as
in part 1. For an infection or reinfection within the window they integrate over the window an
incidence of infection in which previously infected people are infected at `α` times the hazard,
for a hazard ratio `α` (S1 Text, Methods, p. 10); the result is not the formula of part 2. With no
transmission after 2014 and a remote activation rate of 0.15% per year, they report a disease
incidence from the latent pools of 16.5 per 100,000 per year in 2035, when about 11% of the
population would still be infected (Results, "Current Burden of LTBI and End TB Strategy
Targets").

Source: R. M. G. J. Houben and P. J. Dodd, "The global burden of latent tuberculosis infection: a
re-estimation using mathematical modelling", PLoS Medicine 13(10) (2016) e1002152 (the version
read): Methods; Results, "Current Burden of LTBI and End TB Strategy Targets"; and S1 Text,
Methods, "Infection with M.tb for the first time within 2 years" and "Infection or re-infection
with M.tb within 2 years", p. 10. Parts 2 to 4 are derived here. -/
theorem recent_infection_and_reinfection {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {hazard : ℝ → ℝ} (hnonneg : ∀ u, 0 ≤ hazard u)
    (hloc : LocallyIntegrable hazard) {a w T ρ κ : ℝ} (hw : 0 < w) (hwa : w ≤ a)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) {τ σ X : Ω → ℝ} (hτ : Measurable τ) (hσ : Measurable σ)
    (hX : Measurable X) (hτσ : τ ⟂ᵢ[μ] σ) (hτX : τ ⟂ᵢ[μ] X)
    (hτhaz : ∀ t ∈ Icc (T - a) T,
      μ.real {ω | τ ω ≤ t} = ∫ u in T - a..t, hazard u * μ.real {ω | u < τ ω})
    (hσhaz : ∀ t ∈ Icc (T - w) T,
      μ.real {ω | σ ω ≤ t} = ∫ u in T - w..t, (1 - ρ) * hazard u * μ.real {ω | u < σ ω})
    (hXhaz : ∀ t, T ≤ t → μ.real {ω | X ω ≤ t} = ∫ u in T..t, κ * μ.real {ω | u < X ω}) :
    μ.real {ω | T - w < τ ω ∧ τ ω ≤ T} =
        (1 - probEverInfected hazard (a - w) (T - w)) * probEverInfected hazard w T ∧
      μ.real {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} =
        μ.real {ω | T - w < τ ω ∧ τ ω ≤ T} + probEverInfected hazard (a - w) (T - w) *
          (1 - Real.exp (-((1 - ρ) * ∫ u in T - w..T, hazard u))) ∧
      μ.real {ω | T - w < τ ω ∧ τ ω ≤ T} ≤
        μ.real {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} ∧
      μ.real {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} ≤
        probEverInfected hazard w T ∧
      (ρ = 1 → μ.real {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} =
        μ.real {ω | T - w < τ ω ∧ τ ω ≤ T}) ∧
      (ρ = 0 → μ.real {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} =
        probEverInfected hazard w T) ∧
      ∀ t, T < t → HasDerivAt (fun s => μ.real {ω | τ ω ≤ T ∧ X ω ≤ s})
        (κ * μ.real {ω | τ ω ≤ T ∧ t < X ω}) t := by
  have hint : ∀ s t, IntervalIntegrable hazard volume s t := fun s t =>
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  set H₁ := ∫ u in T - a..T - w, hazard u with hH₁
  set H₂ := ∫ u in T - w..T, hazard u with hH₂
  have hH₁0 : 0 ≤ H₁ := intervalIntegral.integral_nonneg (by linarith) fun u _ => hnonneg u
  have hH₂0 : 0 ≤ H₂ := intervalIntegral.integral_nonneg (by linarith) fun u _ => hnonneg u
  -- the survival of the uninfected state, and the cumulative hazard split at `T - w`
  have hS := measureReal_lt_eq_exp_of_hazard hτ (by linarith : T - a ≤ T) (hint _ _) hτhaz
  have hSw : μ.real {ω | T - w < τ ω} = Real.exp (-H₁) := hS (T - w) ⟨by linarith, by linarith⟩
  have hST : μ.real {ω | T < τ ω} = Real.exp (-(H₁ + H₂)) := by
    rw [hS T ⟨by linarith, le_rfl⟩, hH₁, hH₂,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hP₁ : probEverInfected hazard (a - w) (T - w) = 1 - Real.exp (-H₁) := by
    rw [probEverInfected, show T - w - (a - w) = T - a by ring]
  have hP₂ : probEverInfected hazard w T = 1 - Real.exp (-H₂) := rfl
  -- part 1: a first infection within the window
  have hfirst : μ.real {ω | T - w < τ ω ∧ τ ω ≤ T} =
      (1 - probEverInfected hazard (a - w) (T - w)) * probEverInfected hazard w T := by
    have hset : {ω | T - w < τ ω ∧ τ ω ≤ T} = {ω | T - w < τ ω} \ {ω | T < τ ω} := by
      ext ω
      simp [not_lt]
    rw [hset, measureReal_sdiff (s₁ := {ω | T - w < τ ω}) (s₂ := {ω | T < τ ω})
      (fun ω (h : T < τ ω) => (show T - w < τ ω by linarith)) (hτ measurableSet_Ioi)
      (measure_ne_top _ _), hSw, hST, hP₁, hP₂, neg_add, Real.exp_add]
    ring
  -- the prior infection, the reinfection and their independence
  have hprior : μ.real {ω | τ ω ≤ T - w} = probEverInfected hazard (a - w) (T - w) := by
    have hset : {ω | T - w < τ ω} = {ω | τ ω ≤ T - w}ᶜ := by
      ext ω
      simp
    have h := probReal_compl_eq_one_sub (μ := μ) (s := {ω | τ ω ≤ T - w}) (hτ measurableSet_Iic)
    rw [← hset, hSw] at h
    rw [hP₁]
    linarith
  have hre : μ.real {ω | σ ω ≤ T} = 1 - Real.exp (-((1 - ρ) * H₂)) := by
    have h := measureReal_lt_eq_exp_of_hazard (hazard := fun u => (1 - ρ) * hazard u) hσ
      (by linarith : T - w ≤ T) ((hint _ _).const_mul _) hσhaz T ⟨by linarith, le_rfl⟩
    rw [intervalIntegral.integral_const_mul] at h
    have hset : {ω | T < σ ω} = {ω | σ ω ≤ T}ᶜ := by
      ext ω
      simp
    have hc := probReal_compl_eq_one_sub (μ := μ) (s := {ω | σ ω ≤ T}) (hσ measurableSet_Iic)
    rw [← hset, h] at hc
    linarith
  have hind : μ.real ({ω | τ ω ≤ T - w} ∩ {ω | σ ω ≤ T}) =
      μ.real {ω | τ ω ≤ T - w} * μ.real {ω | σ ω ≤ T} := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (hτσ.measure_inter_preimage_eq_mul (Iic (T - w)) (Iic T)
      measurableSet_Iic measurableSet_Iic)
  -- part 2: a first infection or a reinfection within the window
  have hrecent : μ.real {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} =
      μ.real {ω | T - w < τ ω ∧ τ ω ≤ T} + probEverInfected hazard (a - w) (T - w) *
        (1 - Real.exp (-((1 - ρ) * H₂))) := by
    have hset : {ω | (T - w < τ ω ∧ τ ω ≤ T) ∨ (τ ω ≤ T - w ∧ σ ω ≤ T)} =
        {ω | T - w < τ ω ∧ τ ω ≤ T} ∪ ({ω | τ ω ≤ T - w} ∩ {ω | σ ω ≤ T}) := rfl
    have hdisj : Disjoint {ω | T - w < τ ω ∧ τ ω ≤ T}
        ({ω | τ ω ≤ T - w} ∩ {ω | σ ω ≤ T}) := by
      rw [Set.disjoint_left]
      rintro ω ⟨h₁, -⟩ ⟨h₂, -⟩
      exact absurd h₂ (not_le.2 h₁)
    rw [hset, measureReal_union hdisj ((hτ measurableSet_Iic).inter (hσ measurableSet_Iic)),
      hind, hprior, hre]
  -- the protection factor lies between `exp (-H₂)` and `1`
  have hlo : 0 ≤ 1 - Real.exp (-((1 - ρ) * H₂)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith [hρ.2]) hH₂0)))
  have hhi : 1 - Real.exp (-((1 - ρ) * H₂)) ≤ 1 - Real.exp (-H₂) := by
    have : (1 - ρ) * H₂ ≤ H₂ := by nlinarith [hρ.1]
    linarith [Real.exp_le_exp.2 (neg_le_neg this)]
  have hP₁0 : 0 ≤ probEverInfected hazard (a - w) (T - w) :=
    probEverInfected_nonneg hnonneg (by linarith) _
  refine ⟨hfirst, hrecent, ?_, ?_, fun h1 => ?_, fun h0 => ?_, fun t ht => ?_⟩
  · rw [hrecent]
    linarith [mul_nonneg hP₁0 hlo]
  · rw [hrecent, hfirst, hP₂]
    have := mul_le_mul_of_nonneg_left hhi hP₁0
    nlinarith
  · rw [hrecent, h1, sub_self, zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero, add_zero]
  · rw [hrecent, hfirst, h0, sub_zero, one_mul, hP₂]
    ring
  · -- part 4: the disease incidence of the latent pool
    have hindX : ∀ B : Set ℝ, MeasurableSet B → μ.real ({ω | τ ω ≤ T} ∩ X ⁻¹' B) =
        μ.real {ω | τ ω ≤ T} * μ.real (X ⁻¹' B) := by
      intro B hB
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal (hτX.measure_inter_preimage_eq_mul (Iic T) B
        measurableSet_Iic hB)
    have hfun : (fun s => μ.real {ω | τ ω ≤ T ∧ X ω ≤ s}) =
        fun s => μ.real {ω | τ ω ≤ T} * μ.real {ω | X ω ≤ s} := by
      funext s
      exact hindX (Iic s) measurableSet_Iic
    have hlat : μ.real {ω | τ ω ≤ T ∧ t < X ω} =
        μ.real {ω | τ ω ≤ T} * μ.real {ω | t < X ω} :=
      hindX (Ioi t) measurableSet_Ioi
    rw [hfun, hlat, mul_left_comm]
    exact (hasDerivAt_measureReal_le_of_constant_hazard hX hXhaz t ht).const_mul _

end Domains.Biology.Epidemiology.RecentInfectionReinfection
