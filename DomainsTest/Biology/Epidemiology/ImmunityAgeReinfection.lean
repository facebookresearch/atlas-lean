/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImmunityAgeReinfection
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for the immunity-age reinfection model: admissible parameters (those of the source's
numerical section, and a constant reinfection profile), the disease-free equilibrium, the values
of `K`, `J`, `R₀` and `β̄*`, both signs of the bifurcation coefficient `a` with `β̄* > 0` (so that
both cases of the wanted theorem have instances), an endemic equilibrium, and the distance. -/

namespace DomainsTest.Biology.Epidemiology.ImmunityAgeReinfection

open Domains.Biology.Epidemiology.ImmunityAgeReinfection MeasureTheory Set Real

/-! ### Exponential densities -/

private theorem integral_const_mul_exp_Ioi (c : ℝ) {k : ℝ} (hk : 0 < k) :
    ∫ τ in Ioi (0 : ℝ), c * exp (-k * τ) = c / k := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hk) 0, mul_zero, exp_zero]
  field_simp

private theorem intervalIntegral_const_mul_exp (c : ℝ) {k : ℝ} (hk : k ≠ 0) (τ : ℝ) :
    ∫ h in (0 : ℝ)..τ, c * exp (-k * h) = c / k * (1 - exp (-k * τ)) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun h => exp h) (neg_ne_zero.mpr hk), integral_exp]
  simp only [mul_zero, smul_eq_mul, exp_zero]
  field_simp
  ring

/-! ### A constant reinfection profile

`β_{r0} = 1`, with `Λ = u = σ = γ_A = γ_I = 1`, `α = 1 / 100`, `μ = 1 / 10` and
`ρ = θ = ε = 1 / 2`; then `K = 145 / 168`, `J = ∫₀^∞ e^{-τ} dτ = 1` and
`∫₀^∞ e^{-τ} ∫₀^τ 1 dh dτ = 1`. -/

private noncomputable def constParams (βs : ℝ) : Params where
  Λ := 1
  α := 1 / 100
  u := 1
  μ := 1 / 10
  σ := 1
  γA := 1
  γI := 1
  ρ := 1 / 2
  θ := 1 / 2
  ε := 1 / 2
  βs := βs
  βr0 := fun _ => 1

private theorem constParams_admissible {βs : ℝ} (h : 0 < βs) : (constParams βs).Admissible where
  Λ_pos := by norm_num [constParams]
  α_pos := by norm_num [constParams]
  u_pos := by norm_num [constParams]
  μ_pos := by norm_num [constParams]
  σ_pos := by norm_num [constParams]
  γA_pos := by norm_num [constParams]
  γI_pos := by norm_num [constParams]
  ρ_pos := by norm_num [constParams]
  ρ_le_one := by norm_num [constParams]
  θ_pos := by norm_num [constParams]
  θ_le_one := by norm_num [constParams]
  ε_pos := by norm_num [constParams]
  ε_le_one := by norm_num [constParams]
  βs_pos := h
  βr0_pos := fun _ _ => by norm_num [constParams]
  βr0_le_one := fun _ _ => by norm_num [constParams]
  βr0_monotoneOn := fun _ _ _ _ _ => le_rfl

private theorem infectivity_constParams (βs : ℝ) : (constParams βs).infectivity = 145 / 168 := by
  norm_num [Params.infectivity, constParams]

private theorem reinfectionIntegral_constParams (βs : ℝ) :
    (constParams βs).reinfectionIntegral = 1 := by
  have : (constParams βs).reinfectionIntegral = ∫ τ in Ioi (0 : ℝ), 1 * exp (-1 * τ) := rfl
  rw [this, integral_const_mul_exp_Ioi 1 one_pos]
  norm_num

private theorem moment_constParams (βs : ℝ) :
    ∫ τ in Ioi 0, (constParams βs).βr0 τ * exp (-(constParams βs).u * τ) *
      ∫ h in (0 : ℝ)..τ, (constParams βs).βr0 h = 1 := by
  have h1 : (fun τ => (constParams βs).βr0 τ * exp (-(constParams βs).u * τ) *
      ∫ h in (0 : ℝ)..τ, (constParams βs).βr0 h) = fun τ => τ * exp (-τ) := by
    funext τ
    simp only [constParams, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      one_mul, neg_mul]
    ring
  rw [h1]
  have h2 := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) two_pos one_pos
  norm_num at h2
  exact h2

private theorem criticalBeta_constParams (βs : ℝ) :
    (constParams βs).criticalBeta = (8484 / 3625 - βs) * 100 := by
  rw [Params.criticalBeta, infectivity_constParams, reinfectionIntegral_constParams]
  norm_num [constParams]
  ring

private theorem bifurcationCoefficient_constParams (βs : ℝ) :
    (constParams βs).bifurcationCoefficient =
      2 * (145 / 168) * ((8484 / 3625 - βs) * 100 * (1 * (1 / 100 * 2 / (1 / 100 + 1) +
          1 * (1 / 2) * 1 / 2 + 1 * (1 / 2) * 1 / (21 / 10))) -
        1 / (1 / 100 + 1) * (βs + 1 / 100 * ((8484 / 3625 - βs) * 100) * 1) *
          (1 + 1 / 2 + 2 * (1 / 2) / (21 / 10)) -
        1 / 100 / (1 / 100 + 1) * ((8484 / 3625 - βs) * 100) ^ 2 * (145 / 168) * 1) := by
  rw [Params.bifurcationCoefficient, moment_constParams, criticalBeta_constParams,
    infectivity_constParams, reinfectionIntegral_constParams]
  norm_num [constParams]

-- `R₀` at `β̄ = 0` is `u K β_s / ((σ + u) (α + u))`.
example : (constParams 2).reproductionNumber 0 = 3625 / 4242 := by
  rw [Params.reproductionNumber_eq (constParams_admissible two_pos), infectivity_constParams]
  norm_num [constParams]

-- `R₀ = 1` exactly at `β̄*`, below `1` under it and above `1` over it.
example : (constParams 2).reproductionNumber (4936 / 145) = 1 := by
  rw [Params.reproductionNumber_eq_one_iff (constParams_admissible two_pos),
    criticalBeta_constParams]
  norm_num

example : (constParams 2).reproductionNumber 34 < 1 := by
  rw [Params.reproductionNumber_lt_one_iff (constParams_admissible two_pos),
    criticalBeta_constParams]
  norm_num

example : 1 < (constParams 2).reproductionNumber 35 := by
  rw [Params.one_lt_reproductionNumber_iff (constParams_admissible two_pos),
    criticalBeta_constParams]
  norm_num

/-- With `β_s = 2`, `β̄* = 4936 / 145 > 0` and `a = 61675 / 12726 > 0`: an instance of the backward
case of the wanted theorem. -/
example : 0 < (constParams 2).criticalBeta ∧
    (constParams 2).bifurcationCoefficient = 61675 / 12726 := by
  rw [criticalBeta_constParams, bifurcationCoefficient_constParams]
  norm_num

/-- With `β_s = 1`, `β̄* = 19436 / 145 > 0` and `a = -9230225 / 59388 < 0`: an instance of the
forward case of the wanted theorem. -/
example : 0 < (constParams 1).criticalBeta ∧
    (constParams 1).bifurcationCoefficient = -9230225 / 59388 := by
  rw [criticalBeta_constParams, bifurcationCoefficient_constParams]
  norm_num

-- With `β_s = 3`, primary transmission alone is supercritical and `β̄* < 0`.
example : (constParams 3).criticalBeta < 0 ∧ ¬ (constParams 3).reproductionNumber 0 < 1 := by
  rw [← Params.criticalBeta_pos_iff (constParams_admissible three_pos), criticalBeta_constParams]
  norm_num

/-! ### The disease-free equilibrium -/

example : (constParams 2).IsEquilibrium 7 (constParams 2).diseaseFreeEquilibrium :=
  Params.isEquilibrium_diseaseFreeEquilibrium (constParams_admissible two_pos) 7

example : (constParams 2).diseaseFreeEquilibrium.total = 1 := by
  rw [Params.diseaseFreeEquilibrium_total (constParams_admissible two_pos)]
  norm_num [constParams]

example : (constParams 2).diseaseFreeEquilibrium.r 0 = 1 / 101 := by
  norm_num [Params.diseaseFreeEquilibrium, constParams]

example : (constParams 2).diseaseFreeEquilibrium.Nonneg := by
  refine ⟨by norm_num [Params.diseaseFreeEquilibrium, constParams], le_rfl, le_rfl, le_rfl,
    fun τ _ => ?_⟩
  simp only [Params.diseaseFreeEquilibrium, constParams]
  positivity

/-! ### An endemic equilibrium

With the rates of `constParams`, `Λ = 243 / 280`, `β_s = 127 / 35` and `β̄ = 156 / 55`, the state
`S = 1 / 2`, `E = 1 / 5`, `A = 1 / 20`, `I = 1 / 21`, `r(τ) = 431 / 4200 e^{-431 τ / 275}` is an
equilibrium: `N = 145 / 168`, `λ = 1 / 5`, and `431 / 275 = u + β̄ λ` is the decay rate of `r`.
So `IsEquilibrium` has solutions with `E > 0`. -/

private noncomputable def endemicParams : Params :=
  { constParams (127 / 35) with Λ := 243 / 280 }

private noncomputable def endemicState : State where
  S := 1 / 2
  E := 1 / 5
  A := 1 / 20
  I := 1 / 21
  r τ := 431 / 4200 * exp (-(431 / 275) * τ)

private theorem endemicState_total : endemicState.total = 145 / 168 := by
  have : ∫ τ in Ioi 0, endemicState.r τ = 431 / 4200 / (431 / 275) :=
    integral_const_mul_exp_Ioi _ (by norm_num)
  rw [State.total, this]
  norm_num [endemicState]

private theorem infectiousFraction_endemicState :
    endemicParams.infectiousFraction endemicState = 1 / 5 := by
  rw [Params.infectiousFraction, endemicState_total]
  norm_num [endemicParams, constParams, endemicState]

example : endemicParams.IsEquilibrium (156 / 55) endemicState := by
  have hint : IntegrableOn endemicState.r (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(431 / 275 : ℝ) < 0) 0).const_mul _
  refine ⟨hint, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [endemicParams, constParams] using hint
  · rw [infectiousFraction_endemicState]
    norm_num [endemicParams, constParams, endemicState]
  · rw [infectiousFraction_endemicState]
    have : ∫ τ in Ioi 0, 156 / 55 * endemicParams.βr0 τ * endemicState.r τ =
        156 / 55 * 431 / 4200 / (431 / 275) := by
      have h := integral_const_mul_exp_Ioi (156 / 55 * 431 / 4200)
        (by norm_num : (0 : ℝ) < 431 / 275)
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      simp only [endemicParams, constParams, endemicState]
      ring
    rw [this]
    norm_num [endemicParams, constParams, endemicState]
  · norm_num [endemicParams, constParams, endemicState]
  · norm_num [endemicParams, constParams, endemicState]
  · intro τ _
    rw [infectiousFraction_endemicState]
    have : ∫ h in (0 : ℝ)..τ, (156 / 55 * endemicParams.βr0 h * (1 / 5) + endemicParams.u) *
        endemicState.r h = 431 / 4200 * (1 - exp (-(431 / 275) * τ)) := by
      have h := intervalIntegral_const_mul_exp (431 / 275 * (431 / 4200))
        (by norm_num : (431 / 275 : ℝ) ≠ 0) τ
      have heq : (fun h => (156 / 55 * endemicParams.βr0 h * (1 / 5) + endemicParams.u) *
          endemicState.r h) = fun h => 431 / 275 * (431 / 4200) * exp (-(431 / 275) * h) := by
        funext h
        simp only [endemicParams, constParams, endemicState]
        ring
      rw [heq, h]
      field_simp
    rw [this]
    simp only [endemicParams, constParams, endemicState]
    ring

example : endemicState.Nonneg ∧ 0 < endemicState.E := by
  refine ⟨⟨by norm_num [endemicState], by norm_num [endemicState], by norm_num [endemicState],
    by norm_num [endemicState], fun τ _ => ?_⟩, by norm_num [endemicState]⟩
  simp only [endemicState]
  positivity

/-! ### The source's numerical parameters

Jing, Xue and Yang (2024), §3: `Λ = 20000`, `θ = ε = 0.55`, `u = 1 / (75 × 365)`, `α = 10⁻⁶`,
`σ = 1 / 5.2`, `ρ = 0.4`, `γ_A = 1 / 14`, `γ_I = 1 / 7`, `μ = 0.02`, `β_s = 0.1`, and
`β_{r0}(τ) = 1 - η` for `τ < τ̂`, `1 - η e^{-γ (τ - τ̂)}` for `τ ≥ τ̂`, with `τ̂ = 200`,
`η = 0.2` and `γ = 0.5`. These parameters are admissible. -/

private noncomputable def sourceProfile (τ : ℝ) : ℝ :=
  if τ < 200 then 4 / 5 else 1 - 1 / 5 * exp (-(1 / 2) * (τ - 200))

private noncomputable def sourceParams : Params where
  Λ := 20000
  α := 1 / 1000000
  u := 1 / 27375
  μ := 1 / 50
  σ := 5 / 26
  γA := 1 / 14
  γI := 1 / 7
  ρ := 2 / 5
  θ := 11 / 20
  ε := 11 / 20
  βs := 1 / 10
  βr0 := sourceProfile

private theorem exp_le_one_of_ge {τ : ℝ} (h : 200 ≤ τ) : exp (-(1 / 2) * (τ - 200)) ≤ 1 :=
  exp_le_one_iff.mpr (by nlinarith)

example : sourceParams.Admissible where
  Λ_pos := by norm_num [sourceParams]
  α_pos := by norm_num [sourceParams]
  u_pos := by norm_num [sourceParams]
  μ_pos := by norm_num [sourceParams]
  σ_pos := by norm_num [sourceParams]
  γA_pos := by norm_num [sourceParams]
  γI_pos := by norm_num [sourceParams]
  ρ_pos := by norm_num [sourceParams]
  ρ_le_one := by norm_num [sourceParams]
  θ_pos := by norm_num [sourceParams]
  θ_le_one := by norm_num [sourceParams]
  ε_pos := by norm_num [sourceParams]
  ε_le_one := by norm_num [sourceParams]
  βs_pos := by norm_num [sourceParams]
  βr0_pos := fun τ _ => by
    simp only [sourceParams, sourceProfile]
    split_ifs with h
    · norm_num
    · have := exp_le_one_of_ge (not_lt.mp h)
      linarith
  βr0_le_one := fun τ _ => by
    simp only [sourceParams, sourceProfile]
    split_ifs
    · norm_num
    · have := exp_pos (-(1 / 2) * (τ - 200))
      linarith
  βr0_monotoneOn := fun a _ b _ hab => by
    simp only [sourceParams, sourceProfile]
    split_ifs with ha hb hb
    · exact le_rfl
    · have := exp_le_one_of_ge (not_lt.mp hb)
      linarith
    · exact absurd (lt_of_le_of_lt hab hb) ha
    · have : exp (-(1 / 2) * (b - 200)) ≤ exp (-(1 / 2) * (a - 200)) :=
        exp_le_exp.mpr (by nlinarith)
      linarith

/-! ### Distances and the bifurcation predicate -/

example (x : State) : x.l1Dist x = 0 := by
  simp [State.l1Dist]

-- The densities `e^{-τ}` and `0` are at distance `∫₀^∞ e^{-τ} dτ = 1`.
example : (⟨0, 0, 0, 0, fun τ => exp (-1 * τ)⟩ : State).l1Dist ⟨0, 0, 0, 0, fun _ => 0⟩ = 1 := by
  rw [State.l1Dist_eq_ofReal (integrableOn_exp_mul_Ioi (by norm_num) 0) integrableOn_zero]
  have h : ∫ τ in Ioi (0 : ℝ), |exp (-1 * τ) - 0| = 1 := by
    have := integral_const_mul_exp_Ioi 1 one_pos
    simp only [one_mul, div_one] at this
    simpa [abs_of_pos (exp_pos _)] using this
  dsimp only
  rw [h]
  norm_num

-- A density that is not integrable is at distance `∞` from `0`.
example : (⟨0, 0, 0, 0, fun _ => 1⟩ : State).l1Dist ⟨0, 0, 0, 0, fun _ => 0⟩ = ⊤ := by
  rw [State.l1Dist_eq_top_iff]
  have h1 : ((fun _ : ℝ => (1 : ℝ)) - fun _ => 0) = fun _ => 1 := by
    funext
    simp
  dsimp only
  rw [h1, integrableOn_const_iff]
  simp [Real.volume_Ioi]

example (x : State) (p : Params) : ENNReal.ofReal |x.E| ≤ x.l1Dist p.diseaseFreeEquilibrium :=
  Params.abs_E_le_l1Dist_diseaseFreeEquilibrium x

-- A transcritical bifurcation has a nonzero slope.
example (p : Params) : ¬ p.HasTranscriticalBifurcation 0 := fun h => h.1 rfl

end DomainsTest.Biology.Epidemiology.ImmunityAgeReinfection
