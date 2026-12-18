/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Electrolytes.IonicStrength
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!

# Tests for the ionic strength

-/

@[expose] public section

open Chemistry.Electrolytes Chemistry.SolutionComposition

namespace PhyslibExtTest.Chemistry.IonicStrength

/-!

## A. The ionic strength

-/

/-- Sodium chloride at molality `1/10` with the water as an uncharged species, whatever its
content `w`: the ionic strength is `1/10`, from the definition. -/
example (w : ℝ) : ionicStrength ![w, 1/10, 1/10] ![0, 1, -1] = 1/10 := by
  norm_num [ionicStrength, Fin.sum_univ_three]

/-- A mixture of sodium chloride and magnesium sulfate, each at molality `1/10`: the ionic strength
is `1/10 + 4/10 = 1/2`. -/
example : ionicStrength ![1/10, 1/10, 1/10, 1/10] ![1, -1, 2, -2] = 1/2 := by
  norm_num [ionicStrength, Fin.sum_univ_four]

/-- The definition takes arbitrary real contents: a negative content gives a negative term. -/
example : ionicStrength ![-1, 1] ![1, 2] = 3/2 := by
  norm_num [ionicStrength, Fin.sum_univ_two]

/-- Uncharged species do not contribute: the sum over the charged species alone gives the same
ionic strength, here for three species of which the first is uncharged. -/
example (b : Fin 3 → ℝ) :
    ionicStrength (fun i : {i : Fin 3 // ![0, 1, -1] i ≠ 0} ↦ b i) (fun i ↦ ![0, 1, -1] i) =
      ionicStrength b ![0, 1, -1] :=
  ionicStrength_subtype_ne_zero b _

/-- Nonnegative contents give a nonnegative ionic strength. -/
example : 0 ≤ ionicStrength ![1/10, 2/10] ![2, -1] :=
  ionicStrength_nonneg (fun i ↦ by fin_cases i <;> norm_num) _

/-!

## B. Single strong electrolytes

-/

/-- The single strong electrolyte formula for two ion species, with no other species. -/
example (m νp νq : ℝ) (zp zq : ℤ) :
    ionicStrength ![νp * m, νq * m] ![zp, zq] =
      1 / 2 * m * (νp * (zp : ℝ) ^ 2 + νq * (zq : ℝ) ^ 2) :=
  ionicStrength_eq_of_strongElectrolyte (p := 0) (q := 1) (by decide)
    (fun i h0 h1 ↦ by fin_cases i <;> simp_all) rfl rfl

/-- Calcium chloride `CaCl₂` (`ν₊ = 1`, `ν₋ = 2`, `z₊ = 2`, `z₋ = -1`) at molality `m`: the ionic
strength is `3 m`. -/
example (m : ℝ) : ionicStrength ![m, 2 * m] ![2, -1] = 3 * m := by
  rw [ionicStrength_eq_of_strongElectrolyte (p := 0) (q := 1) (m := m) (νp := 1) (νq := 2)
    (by decide) (fun i h0 h1 ↦ by fin_cases i <;> simp_all) (by simp) (by simp)]
  norm_num
  ring

/-- Sodium chloride at molality `1/10`, with the water as an uncharged species: the uni-univalent
case gives `1/10`. -/
example : ionicStrength ![55, 1/10, 1/10] ![0, 1, -1] = 1/10 :=
  ionicStrength_eq_of_uniUnivalent (p := 1) (q := 2) (by decide)
    (fun i h1 h2 ↦ by fin_cases i <;> simp_all) (by simp) (by simp) (by simp) (by simp)

/-- Magnesium sulfate at molality `m`, with the water as an uncharged species: the 2:2 case gives
`4 m`. -/
example (m : ℝ) : ionicStrength ![55, m, m] ![0, 2, -2] = 4 * m :=
  ionicStrength_eq_of_biBivalent (p := 1) (q := 2) (by decide)
    (fun i h1 h2 ↦ by fin_cases i <;> simp_all) (by simp) (by simp) (by simp) (by simp)

/-!

## C. The molality and concentration bases

-/

/-- Contents scaled by `ρ` scale the ionic strength by `ρ`. -/
example (m : Fin 2 → ℝ) (ρ : ℝ) :
    ionicStrength (fun i ↦ ρ * m i) ![1, -1] = ρ * ionicStrength m ![1, -1] :=
  ionicStrength_eq_mul_of_forall_eq_mul (fun _ ↦ rfl) _

/-- Amounts `1/10` of a cation and an anion in a solution of solvent mass `1` and volume `5/4`:
the molality-basis ionic strength is `1/10` and the concentration-basis ionic strength is
`(1 / (5/4)) * (1/10) = 2/25`. -/
example : ionicStrength (fun i ↦ molarity (![1/10, 1/10] i) (5/4)) ![1, -1] = 2/25 := by
  rw [ionicStrength_molarity_eq_mul_molality _ _ (w := 1) one_ne_zero]
  norm_num [ionicStrength, molality, Fin.sum_univ_two]

/-- For a solution volume `0` both bases are related through `x / 0 = 0`: the concentration-basis
ionic strength is `0`. -/
example (n : Fin 2 → ℝ) (z : Fin 2 → ℤ) : ionicStrength (fun i ↦ molarity (n i) 0) z = 0 := by
  rw [ionicStrength_molarity_eq_mul_molality n z one_ne_zero, div_zero, zero_mul]

end PhyslibExtTest.Chemistry.IonicStrength
