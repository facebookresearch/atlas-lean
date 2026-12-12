/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredDengueLotka

/-! Tests for the age-structured dengue model: the infectious-period kernel at constant rates,
the disease-free profiles at a constant vaccination rate, a model with no host-to-mosquito
transmission, and the next-generation matrices at concrete parameters. -/

open Real Set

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
  s₀ := fun ζ => exp (-ζ)
  v₀ := fun ζ => 1 - exp (-ζ)
  α := fun _ => α
  κH := fun _ => 1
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
    simp [diseaseFreeState, constModel, intervalIntegral.integral_const, mul_comm]

/-- Without host-to-mosquito transmission the basic effective reproduction number is `0`. -/
theorem basicEffectiveReproductionNumber_constModel (α : ℝ) :
    (constModel α).basicEffectiveReproductionNumber = 0 := by
  simp [FrozenParameters.basicEffectiveReproductionNumber, FrozenParameters.lotkaFunction,
    constModel]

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
