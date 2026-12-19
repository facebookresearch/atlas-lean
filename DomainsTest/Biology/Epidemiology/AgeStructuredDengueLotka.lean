/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredDengueLotka
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Tests for the age-structured dengue model: the infectious-period kernel at constant rates,
the disease-free profiles at a constant vaccination rate, the value of the basic effective
reproduction number for constant rates with an exponential age density, and the
next-generation matrices at concrete parameters. -/

open MeasureTheory Real Set

namespace DomainsTest.Biology.Epidemiology.AgeStructuredDengueLotka

open Domains.Biology.Epidemiology.AgeStructuredDengueLotka

/-- Constant parameters: unit asymptomatic recovery, unit symptomatic recovery with unit
hospitalisation rate, a quarter of infections symptomatic, vaccination at rate `α = 1`, and no
host-to-mosquito transmission. -/
noncomputable def constModel (α : ℝ) : FrozenParameters where
  βh := fun _ => 1
  βm := fun _ => 0
  f := fun _ => 1 / 4
  κa := fun _ => 1
  κs := fun _ => 1
  δ := fun _ => 1
  σ := fun _ => 0
  α := fun _ => α
  κH := fun _ => 1
  μH := fun _ => 0
  p₀ := fun ζ => exp (-ζ)
  Nm := 1
  Λm := 1

/-- The source's example data for the reproduction number: constant rates with
`β_h = 4`, `β_m = 2`, only asymptomatic infections recovering at unit rate, no vaccination and
no sexual transmission, with the exponential age density `p⁰(ζ) = e^{-ζ}` and unit mosquito
population and recruitment. -/
noncomputable def expModel : FrozenParameters where
  βh := fun _ => 4
  βm := fun _ => 2
  f := fun _ => 0
  κa := fun _ => 1
  κs := fun _ => 1
  δ := fun _ => 0
  σ := fun _ => 0
  α := fun _ => 0
  κH := fun _ => 0
  μH := fun _ => 0
  p₀ := fun ζ => exp (-ζ)
  Nm := 1
  Λm := 1

/-- At constant rates the infectious-period kernel is the mixture
`(1 - f) e^{-κₐ (ζ - η)} + f e^{-(κₛ + δ)(ζ - η)}`, here
`(3/4) e^{-(ζ - η)} + (1/4) e^{-2 (ζ - η)}`. -/
theorem survival_constModel (α η ζ : ℝ) :
    (constModel α).survival η ζ =
      3 / 4 * exp (-(ζ - η)) + 1 / 4 * exp (-(2 * (ζ - η))) := by
  simp only [FrozenParameters.survival, constModel]
  norm_num [intervalIntegral.integral_const, mul_comm, two_mul, mul_sub]

/-- At a constant vaccination rate `α` the disease-free profiles are `s⁰(ζ) = e^{-α ζ}` and
`v⁰(ζ) = 1 - e^{-α ζ}`, and every mosquito is susceptible. -/
theorem diseaseFreeState_constModel (α t ζ : ℝ) :
    (diseaseFreeState (constModel α)).s t ζ = exp (-(α * ζ)) ∧
      (diseaseFreeState (constModel α)).v t ζ = 1 - exp (-(α * ζ)) ∧
      (diseaseFreeState (constModel α)).sm t = 1 ∧
      (diseaseFreeState (constModel α)).im t = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;>
    simp [diseaseFreeState, constModel, FrozenParameters.diseaseFreeSusceptible,
      FrozenParameters.diseaseFreeVaccinated, intervalIntegral.integral_const, mul_comm]

/-- Without host-to-mosquito transmission the basic effective reproduction number is `0`. -/
theorem basicEffectiveReproductionNumber_constModel (α : ℝ) :
    (constModel α).basicEffectiveReproductionNumber = 0 := by
  simp [FrozenParameters.basicEffectiveReproductionNumber, FrozenParameters.lotkaFunction,
    constModel]

/-- **The basic effective reproduction number of the example data.** With `β_h = 4`,
`β_m = 2`, only asymptomatic infections recovering at unit rate, no vaccination and the
exponential age density `e^{-ζ}`, the closed form of the source gives

`R⁰_eff = ∫₀^∞ 2 e^{-ζ} ∫₀^ζ 4 e^{-(ζ-η)} dη dζ = 8 (1 - 1/2) = 4`. -/
theorem basicEffectiveReproductionNumber_expModel :
    expModel.basicEffectiveReproductionNumber = 4 := by
  have hsusc : ∀ η : ℝ, expModel.susceptibility η = 1 := by
    intro η
    simp [FrozenParameters.susceptibility, FrozenParameters.diseaseFreeSusceptible,
      FrozenParameters.diseaseFreeVaccinated, expModel]
  have hsurv : ∀ η ζ : ℝ, expModel.survival η ζ = exp (-ζ) * exp η := by
    intro η ζ
    rw [FrozenParameters.survival]
    simp only [expModel, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      zero_mul, add_zero, one_mul]
    rw [show -(ζ - η) = -ζ + η by ring, Real.exp_add]
  have hinner : ∀ ζ : ℝ, (∫ η in (0 : ℝ)..ζ, expModel.βh η * expModel.susceptibility η *
      expModel.survival η ζ * exp (-(0 * (ζ - η)))) = 4 - 4 * exp (-ζ) := by
    intro ζ
    have hpt : ∀ η : ℝ, expModel.βh η * expModel.susceptibility η * expModel.survival η ζ *
        exp (-(0 * (ζ - η))) = (4 * exp (-ζ)) * exp η := by
      intro η; rw [hsusc, hsurv]; simp [expModel]; ring
    have hexp : exp (-ζ) * exp ζ = 1 := by rw [← Real.exp_add]; simp
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_exp]
    rw [mul_sub, Real.exp_zero, mul_assoc, hexp]
    ring
  have hform : expModel.basicEffectiveReproductionNumber =
      ∫ ζ in Ioi (0 : ℝ), (8 * exp (-ζ) - 8 * exp (-(2 * ζ))) := by
    rw [FrozenParameters.basicEffectiveReproductionNumber, FrozenParameters.lotkaFunction]
    have : ∀ ζ : ℝ, expModel.βm ζ * expModel.p₀ ζ *
        (∫ η in (0 : ℝ)..ζ, expModel.βh η * expModel.susceptibility η *
          expModel.survival η ζ * exp (-(0 * (ζ - η)))) =
        8 * exp (-ζ) - 8 * exp (-(2 * ζ)) := by
      intro ζ
      rw [hinner ζ]
      have h2 : exp (-(2 * ζ)) = exp (-ζ) * exp (-ζ) := by
        rw [← Real.exp_add]; ring_nf
      simp only [expModel, h2]
      ring
    simp_rw [this]
    simp [expModel]
  rw [hform]
  have h1 : Integrable (fun x : ℝ => 8 * exp (-x)) (volume.restrict (Ioi 0)) := by
    simpa using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul 8
  have h2 : Integrable (fun x : ℝ => 8 * exp (-(2 * x))) (volume.restrict (Ioi 0)) := by
    simpa [neg_mul] using (exp_neg_integrableOn_Ioi 0 two_pos).const_mul 8
  have e1 : (∫ x in Ioi (0 : ℝ), 8 * exp (-x)) = 8 := by
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero]; ring
  have e2 : (∫ x in Ioi (0 : ℝ), 8 * exp (-(2 * x))) = 4 := by
    rw [MeasureTheory.integral_const_mul]
    have := integral_comp_mul_left_Ioi (fun y : ℝ => exp (-y)) 0 two_pos
    simp only [mul_zero, smul_eq_mul] at this
    rw [this, integral_exp_neg_Ioi_zero]
    norm_num
  have hsub := MeasureTheory.integral_sub h1 h2
  rw [hsub, e1, e2]
  norm_num

/-- The next-generation matrices of the age-independent model at unit parameters: the
new-infection matrix has the two host entries `3/4` and `1/4` in its mosquito column and `1`
in its host row, and the transition matrix is the diagonal of the exit rates. -/
theorem ageIndependent_entries :
    ageIndependentF 1 1 1 1 1 1 (1 / 4) 0 2 = 3 / 4 ∧
      ageIndependentF 1 1 1 1 1 1 (1 / 4) 1 2 = 1 / 4 ∧
      ageIndependentF 1 1 1 1 1 1 (1 / 4) 2 0 = 1 ∧
      ageIndependentV 1 1 1 1 1 0 0 = 2 ∧
      ageIndependentV 1 1 1 1 1 2 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ageIndependentF, ageIndependentV]

/-- The quantity under the square root of the age-independent reproduction number at those
parameters is `(1/4)/3 + (3/4)/2 = 11/24`. -/
theorem ageIndependentSquare_value :
    ageIndependentSquare 1 1 1 1 1 1 1 (1 / 4) 1 1 1 1 = 11 / 24 := by
  norm_num [ageIndependentSquare]

end DomainsTest.Biology.Epidemiology.AgeStructuredDengueLotka
