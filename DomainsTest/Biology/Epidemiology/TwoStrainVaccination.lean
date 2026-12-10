/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoStrainVaccination

/-!
# Tests for the two-strain SIR model with vaccination

The parameters of the source's example, `β₁ = 3/5`, `β₂ = 1/5`, `γ = α = 1/10`, `N = 1000`, at
the vaccination rates `ν = 0` (co-existence behaviour: `R₁ = 6`, `R₂ = 2`, `R₁₂ = 3/2`,
`R₂₁ = 7/6`) and `ν = 1/5` (strain-2-only behaviour: `R₁ = 2`, `R₁₂ = 3/4`, `R₂₁ = 3/2`): the
vector field, the reproduction numbers, the equilibria and the strain numbers, each computed
exactly, the behaviour classes, and the main theorem applied to these parameters, which shows its
hypotheses satisfiable and its conclusions concrete.
-/

open Set

namespace DomainsTest.Biology.Epidemiology.TwoStrainVaccination

open Domains.Biology.Epidemiology.TwoStrainVaccination

/-! ### The vector field -/

/-- The vector field at the state `(500, 10, 20, 470)`, with `ν = 1/5`. -/
example : field (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 ![500, 10, 20, 470] =
    ![-(58 : ℝ), 2, 47 / 25, 1353 / 25] := by
  funext i
  fin_cases i <;> simp [field] <;> norm_num

/-- The total population is conserved: the four rates sum to `0`. -/
example (β₁ β₂ ν γ α N : ℝ) (x : Fin 4 → ℝ) : ∑ i, field β₁ β₂ ν γ α N x i = 0 := by
  simp [field, Fin.sum_univ_four]
  ring

/-! ### The reproduction numbers -/

/-- `R₁ = 6` without vaccination. -/
example : R1 (3 / 5) 0 (1 / 10) (1 / 10) = 6 := by norm_num [R1]

/-- `R₁ = 2` at `ν = 1/5`. -/
example : R1 (3 / 5) (1 / 5) (1 / 10) (1 / 10) = 2 := by norm_num [R1]

/-- `R₂ = 2`, whatever the vaccination rate. -/
example : R2 (1 / 5) (1 / 10) = 2 := by norm_num [R2]

/-- `R₀ = max {6, 2} = 6` without vaccination. -/
example : R0 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10) = 6 := by norm_num [R0, R1, R2]

/-- `R₀ = max {3/5, 2} = 2` at `ν = 9/10`, where `R₂` is the larger. -/
example : R0 (3 / 5) (1 / 5) (9 / 10) (1 / 10) (1 / 10) = 2 := by norm_num [R0, R1, R2]

/-- `R₁₂ = 3/2` without vaccination. -/
example : R12 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10) = 3 / 2 := by norm_num [R12]

/-- `R₁₂ = 3/4` at `ν = 1/5`. -/
example : R12 (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10) = 3 / 4 := by norm_num [R12]

/-- `R₂₁ = 7/6` without vaccination. -/
example : R21 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10) = 7 / 6 := by norm_num [R21]

/-- `R₂₁ = 3/2` at `ν = 1/5`. -/
example : R21 (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10) = 3 / 2 := by norm_num [R21]

/-! ### The behaviour classes -/

/-- Without vaccination the source's example exhibits co-existence behaviour. -/
example : Exhibits (R0 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10)) (R1 (3 / 5) 0 (1 / 10) (1 / 10))
    (R2 (1 / 5) (1 / 10)) (R12 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10))
    (R21 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10)) .coexistence := by
  norm_num [Exhibits, R1, R2, R12, R21]

/-- At `ν = 1/5` it exhibits strain-2-only behaviour, through the second alternative. -/
example : Exhibits (R0 (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10))
    (R1 (3 / 5) (1 / 5) (1 / 10) (1 / 10)) (R2 (1 / 5) (1 / 10))
    (R12 (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10))
    (R21 (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10)) .strainTwoOnly := by
  norm_num [Exhibits, R1, R2, R12, R21]

/-- Disease-free behaviour is `R₀ < 1`. -/
example : Exhibits (1 / 2) 0 0 0 0 .diseaseFree := by norm_num [Exhibits]

/-- Strain-1-only behaviour through its first alternative, `R₁ > 1 > R₂`. -/
example : Exhibits 2 2 (1 / 2) 0 0 .strainOneOnly := by norm_num [Exhibits]

/-- Strain-1-only behaviour through its second alternative, `R₁, R₂, R₁₂ > 1 > R₂₁`. -/
example : Exhibits 3 3 2 2 (1 / 2) .strainOneOnly := by norm_num [Exhibits]

/-- Strain-2-only behaviour through its first alternative, `R₂ > 1 > R₁`. -/
example : Exhibits 2 (1 / 2) 2 0 0 .strainTwoOnly := by norm_num [Exhibits]

/-- A boundary value is no behaviour: with `R₁ = 1` and `R₂ = 2` none of the four classes holds. -/
example (b : Behavior) : ¬ Exhibits 2 1 2 (1 / 2) 2 b := by
  cases b <;> norm_num [Exhibits]

/-- Strain-1-only behaviour carries down to lower vaccination rates: for `β₁ = 2`, `β₂ = 1/5`,
`γ = 1/10` and `α = 1` it holds at `ν = 1/100` (second alternative), hence at `ν = 0`. -/
example : Exhibits (R0 2 (1 / 5) 0 (1 / 10) 1) (R1 2 0 (1 / 10) 1) (R2 (1 / 5) (1 / 10))
    (R12 2 (1 / 5) 0 (1 / 10) 1) (R21 2 (1 / 5) 0 (1 / 10) 1) .strainOneOnly := by
  refine exhibits_strainOneOnly_of_le (ν' := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) ?_
  norm_num [Exhibits, R1, R2, R12, R21]

/-! ### Equilibria and strain numbers -/

/-- The new-infection rates at the state `(500, 10, 20, 470)` and infected levels `(10, 20)`. -/
example : newInfections (3 / 5) (1 / 5) 1000 ![500, 10, 20, 470] ![10, 20] = ![3, 194 / 50] := by
  funext i
  fin_cases i <;> simp [newInfections] <;> norm_num

/-- The recovery rates at infected levels `(10, 20)`. -/
example : transfers (1 / 10) ![10, 20] = ![1, 2] := by
  funext i
  fin_cases i <;> norm_num [transfers]

/-- The disease-free equilibrium at `ν = 1/5`: `(1000/3, 0, 0, 2000/3)`. -/
example : dfe (1 / 5) (1 / 10) 1000 = ![1000 / 3, 0, 0, 2000 / 3] := by
  funext i
  fin_cases i <;> simp [dfe] <;> norm_num

/-- The strain-2-only equilibrium at `ν = 1/5`: `(125, 0, 500, 375)`. -/
example : strainTwoEq (1 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 = ![125, 0, 500, 375] := by
  funext i
  fin_cases i <;> simp [strainTwoEq] <;> norm_num

/-- The strain-1-only equilibrium at `ν = 1/5`: `(500/3, 250, 0, 1750/3)`. -/
example : strainOneEq (3 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 = ![500 / 3, 250, 0, 1750 / 3] := by
  funext i
  fin_cases i <;> simp [strainOneEq] <;> norm_num

/-- The strain-1 number at the state `(125, 0, 500, 375)` is `(β₁ S/N)/γ = 3/4`. -/
example : strainNumber (3 / 5) (1 / 5) (1 / 10) 1000 ![125, 0, 500, 375] 0 = 3 / 4 := by
  rw [strainNumber_zero (by norm_num) _ (by norm_num)]
  norm_num

/-- The strain-2 number at the state `(500/3, 250, 0, 1750/3)` is
`(β₂ (S + R)/N)/γ = 3/2`. -/
example : strainNumber (3 / 5) (1 / 5) (1 / 10) 1000 ![500 / 3, 250, 0, 1750 / 3] 1 = 3 / 2 := by
  rw [strainNumber_one (by norm_num) _ (by norm_num)]
  norm_num

/-! ### The main theorem on the source's example -/

/-- Non-vacuity of `reproduction_numbers`: its hypotheses hold for the source's example at
`ν = 1/5`, where it shows that `(125, 0, 500, 375)` is the strain-2-only equilibrium, that the
strain-1 number there is `R₁₂ = 3/4`, and that `(500/3, 250, 0, 1750/3)` is the strain-1-only
equilibrium, with strain-2 number `R₂₁ = 3/2`. -/
example :
    field (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 ![125, 0, 500, 375] = 0 ∧
      strainNumber (3 / 5) (1 / 5) (1 / 10) 1000 ![125, 0, 500, 375] 0 = 3 / 4 ∧
      field (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 ![500 / 3, 250, 0, 1750 / 3] = 0 ∧
      strainNumber (3 / 5) (1 / 5) (1 / 10) 1000 ![500 / 3, 250, 0, 1750 / 3] 1 = 3 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, h₂, h₁, -, -, -⟩ :=
    reproduction_numbers (β₁ := 3 / 5) (β₂ := 1 / 5) (ν := 1 / 5) (γ := 1 / 10) (α := 1 / 10)
      (N := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨hE₂, -, -, hR₁₂⟩ := h₂ (by norm_num)
  obtain ⟨hE₁, -, -, hR₂₁⟩ := h₁ (by norm_num [R1])
  have e₂ : strainTwoEq (1 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 = ![125, 0, 500, 375] := by
    funext i
    fin_cases i <;> simp [strainTwoEq] <;> norm_num
  have e₁ : strainOneEq (3 / 5) (1 / 5) (1 / 10) (1 / 10) 1000 = ![500 / 3, 250, 0, 1750 / 3] := by
    funext i
    fin_cases i <;> simp [strainOneEq] <;> norm_num
  rw [e₂] at hE₂ hR₁₂
  rw [e₁] at hE₁ hR₂₁
  refine ⟨((hE₂ _).2 rfl).1, by rw [hR₁₂]; norm_num [R12], ((hE₁ _).2 rfl).1,
    by rw [hR₂₁]; norm_num [R21]⟩

/-- `R₀` is the spectral radius of the next-generation matrix at the disease-free equilibrium:
`6` for the source's example without vaccination. -/
example : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (LinearMap.toMatrix' (fderiv ℝ (newInfections (3 / 5) (1 / 5) 1000 (dfe 0 (1 / 10) 1000)) 0 :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ))
    (LinearMap.toMatrix' (fderiv ℝ (transfers (1 / 10)) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) = 6 := by
  rw [R0_dfe (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)]
  norm_num [R0, R1, R2]

/-- Vaccination lowers `R₁₂` from `3/2` to `3/4` between `ν = 0` and `ν = 1/5`, as the
monotonicity of `reproduction_numbers` says. -/
example : R12 (3 / 5) (1 / 5) (1 / 5) (1 / 10) (1 / 10) < R12 (3 / 5) (1 / 5) 0 (1 / 10) (1 / 10) :=
  R12_strictAntiOn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mem_Ici.2 le_rfl)
    (mem_Ici.2 (by norm_num)) (by norm_num)

end DomainsTest.Biology.Epidemiology.TwoStrainVaccination
