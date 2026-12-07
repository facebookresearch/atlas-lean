/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PassiveDonnanEquilibrium

/-! # Tests for the passive Donnan equilibrium

A concrete passive two-compartment instance with bath concentrations
`[Na]_e = 140`, `[K]_e = 5`, `[Cl]_e = 110`, impermeant solute `Y = 35` of
valence `-1` and osmolarity `O_e = 290`, fixed amounts `X = 1`, impermeant
valences `-1` (compartment A, the `z_j² = 1` branch) and `2` (compartment B,
the `z_j² ≠ 1` branch), unit conductances and permeabilities and zero pump
rates. The tests apply `passive_donnan_equilibrium`, check `ξ₀ = 35`,
`D₀ = 220` and that the equilibrium chloride and sodium in A are `110` and
`140`, and derive that the two equilibrium chloride concentrations differ.
-/

namespace DomainsTest.Biology.PassiveDonnanEquilibrium

open WantedExt.Biology.PassiveDonnanEquilibriumWanted
open scoped BigOperators

/-- A concrete passive two-compartment instance exercising both `ξ` branches. -/
private def testParams : Parameters where
  R := 1
  T := 1
  F := 1
  bath := fun i => if i = 0 then 140 else if i = 1 then 5 else 110
  Y := 35
  zY := -1
  O := 290
  X := fun _ => 1
  z := fun j => if j = 0 then -1 else 2
  g := fun _ _ => 1
  ν := fun _ => 1
  pumpRate := fun _ => 0

private theorem test_ionValence_zero : ionValence 0 = (1 : ℝ) :=
  ite_eq_right (by decide)
private theorem test_ionValence_one : ionValence 1 = (1 : ℝ) :=
  ite_eq_right (by decide)
private theorem test_ionValence_two : ionValence 2 = (-1 : ℝ) := ite_eq_left rfl

private theorem test_bath0 : testParams.bath 0 = (140 : ℝ) := by
  have h : testParams.bath 0
      = (if (0 : Fin 3) = 0 then (140 : ℝ) else if (0 : Fin 3) = 1 then 5 else 110) :=
    rfl
  rw [h, ite_eq_left rfl]
private theorem test_bath1 : testParams.bath 1 = (5 : ℝ) := by
  have h : testParams.bath 1
      = (if (1 : Fin 3) = 0 then (140 : ℝ) else if (1 : Fin 3) = 1 then 5 else 110) :=
    rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
private theorem test_bath2 : testParams.bath 2 = (110 : ℝ) := by
  have h : testParams.bath 2
      = (if (2 : Fin 3) = 0 then (140 : ℝ) else if (2 : Fin 3) = 1 then 5 else 110) :=
    rfl
  rw [h, ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
private theorem test_Y : testParams.Y = (35 : ℝ) := rfl
private theorem test_zY : testParams.zY = (-1 : ℝ) := rfl
private theorem test_O : testParams.O = (290 : ℝ) := rfl
private theorem test_z0 : testParams.z 0 = (-1 : ℝ) := by
  have h : testParams.z 0 = (if (0 : Fin 2) = 0 then (-1 : ℝ) else 2) := rfl
  rw [h, ite_eq_left rfl]
private theorem test_z1 : testParams.z 1 = (2 : ℝ) := by
  have h : testParams.z 1 = (if (1 : Fin 2) = 0 then (-1 : ℝ) else 2) := rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- The bath concentrations are positive. -/
private theorem test_bath_pos : ∀ i, 0 < testParams.bath i := by
  intro i
  fin_cases i
  · change 0 < testParams.bath 0
    rw [test_bath0]
    norm_num
  · change 0 < testParams.bath 1
    rw [test_bath1]
    norm_num
  · change 0 < testParams.bath 2
    rw [test_bath2]
    norm_num

/-- The bath is electroneutral: `140 + 5 - 110 - 35 = 0`. -/
private theorem test_neutral :
    (∑ i, ionValence i * testParams.bath i) + testParams.zY * testParams.Y = 0 := by
  rw [Fin.sum_univ_three, test_ionValence_zero, test_ionValence_one,
    test_ionValence_two, test_bath0, test_bath1, test_bath2, test_zY, test_Y]
  norm_num

/-- The bath osmolarity is the sum of its solutes: `290 = 140 + 5 + 110 + 35`. -/
private theorem test_osmolarity :
    testParams.O = (∑ i, testParams.bath i) + testParams.Y := by
  rw [test_O, Fin.sum_univ_three, test_bath0, test_bath1, test_bath2, test_Y]
  norm_num

/-- The fixed amounts are positive. -/
private theorem test_X_pos : ∀ j, 0 < testParams.X j := by
  intro j
  have h : testParams.X j = (1 : ℝ) := rfl
  rw [h]
  norm_num

/-- The bath impermeant concentration is positive. -/
private theorem test_Y_pos : 0 < testParams.Y := by
  rw [test_Y]
  norm_num

/-- The instance is passive: zero pumps, unit conductances and permeabilities. -/
private theorem test_passive : Passive testParams := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h : testParams.pumpRate j = (0 : ℝ) := rfl
    exact h
  · intro i k
    have h : testParams.g i k = (1 : ℝ) := rfl
    rw [h]
    norm_num
  · intro i
    have h0 : testParams.g i 0 = (1 : ℝ) := rfl
    have h1 : testParams.g i 1 = (1 : ℝ) := rfl
    unfold TwoPositive
    refine Or.inl ⟨?_, ?_⟩
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  · intro k
    have h : testParams.ν k = (1 : ℝ) := rfl
    rw [h]
    norm_num
  · have h0 : testParams.ν 0 = (1 : ℝ) := rfl
    have h1 : testParams.ν 1 = (1 : ℝ) := rfl
    unfold TwoPositive
    refine Or.inl ⟨?_, ?_⟩
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num

/-- The theorem applies to the concrete instance. -/
private theorem test_applies :
    4 * ceqSq testParams < testParams.O ^ 2
      ∧ (∀ j, 0 < xi testParams j)
      ∧ ∃ sEq : State, IsEquilibrium testParams sEq ∧ ∀ j : Fin 2,
        0 < denominator testParams j
          ∧ testParams.X j / volume sEq j = xi testParams j
          ∧ concentration sEq j 2 = denominator testParams j / 2
          ∧ concentration sEq j 0
            = 2 * testParams.bath 0 * testParams.bath 2 / denominator testParams j
          ∧ concentration sEq j 1
            = 2 * testParams.bath 1 * testParams.bath 2 / denominator testParams j
          ∧ volume sEq j = testParams.X j / xi testParams j
          ∧ potential sEq j = testParams.R * testParams.T / testParams.F *
            Real.log (denominator testParams j / (2 * testParams.bath 2)) :=
  passive_donnan_equilibrium testParams one_pos one_pos one_pos test_bath_pos
    test_Y_pos test_neutral test_osmolarity test_X_pos test_passive

/-- In compartment A (`z = -1`), `ξ` takes the `z_j² = 1` branch. -/
private theorem test_xi_branch1 : xi testParams 0
    = (testParams.O ^ 2 - 4 * ceqSq testParams) / (2 * testParams.O) := by
  have hsq : testParams.z 0 ^ 2 = 1 := by
    rw [test_z0]
    norm_num
  unfold xi
  rw [ite_eq_left hsq]

/-- In compartment B (`z = 2`), `ξ` takes the `z_j² ≠ 1` branch. -/
private theorem test_xi_branch2 : xi testParams 1
    = (testParams.O
        - Real.sqrt (4 * (1 - testParams.z 1 ^ 2) * ceqSq testParams
          + testParams.z 1 ^ 2 * testParams.O ^ 2)) / (1 - testParams.z 1 ^ 2) := by
  have hsq : testParams.z 1 ^ 2 ≠ 1 := by
    rw [test_z1]
    norm_num
  unfold xi
  rw [ite_eq_right hsq]

/-- `C_eq² = 110 * (140 + 5) = 15950` on the instance. -/
private theorem test_ceqSq : ceqSq testParams = 15950 := by
  have h : ceqSq testParams
      = testParams.bath 2 * (testParams.bath 0 + testParams.bath 1) := rfl
  rw [h, test_bath0, test_bath1, test_bath2]
  norm_num

/-- On the instance, `ξ₀ = (290² - 4 * 15950) / 580 = 35`. -/
private theorem test_xi0 : xi testParams 0 = 35 := by
  rw [test_xi_branch1, test_O, test_ceqSq]
  norm_num

/-- On the instance, `D₀ = 290 + (-1 - 1) * 35 = 220`. -/
private theorem test_denominator0 : denominator testParams 0 = 220 := by
  have hDeq : denominator testParams 0
      = testParams.O + (testParams.z 0 - 1) * xi testParams 0 := rfl
  rw [hDeq, test_O, test_z0, test_xi0]
  norm_num

/-- The equilibrium chloride and sodium in A are `110` and `140`. -/
private theorem test_eq_values_A : ∃ sEq : State,
    IsEquilibrium testParams sEq
      ∧ concentration sEq 0 2 = 110 ∧ concentration sEq 0 0 = 140 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test_applies
  obtain ⟨-, -, hcCl, hcNa, -, -, -⟩ := hj 0
  refine ⟨sEq, hEq, ?_, ?_⟩
  · rw [hcCl, test_denominator0]
    norm_num
  · rw [hcNa, test_bath0, test_bath2, test_denominator0]
    norm_num

/-- The two compartments genuinely differ: with `ξ₀, ξ₁ > 0`,
`D₀ = 290 - 2ξ₀ < 290 < 290 + ξ₁ = D₁`, so the equilibrium chloride
concentrations differ. -/
private theorem test_chloride_differ : ∃ sEq : State,
    IsEquilibrium testParams sEq
      ∧ concentration sEq 0 2 < concentration sEq 1 2 := by
  obtain ⟨-, hξ, sEq, hEq, hj⟩ := test_applies
  have hD0 : denominator testParams 0 = 290 + (-1 - 1) * xi testParams 0 := by
    have hDeq : denominator testParams 0
        = testParams.O + (testParams.z 0 - 1) * xi testParams 0 := rfl
    rw [hDeq, test_O, test_z0]
  have hD1 : denominator testParams 1 = 290 + (2 - 1) * xi testParams 1 := by
    have hDeq : denominator testParams 1
        = testParams.O + (testParams.z 1 - 1) * xi testParams 1 := rfl
    rw [hDeq, test_O, test_z1]
  have hξ0 := hξ 0
  have hξ1 := hξ 1
  have hlt : denominator testParams 0 < denominator testParams 1 := by
    rw [hD0, hD1]
    linarith
  obtain ⟨-, -, hc0, -, -, -, -⟩ := hj 0
  obtain ⟨-, -, hc1, -, -, -, -⟩ := hj 1
  refine ⟨sEq, hEq, ?_⟩
  rw [hc0, hc1]
  linarith

end DomainsTest.Biology.PassiveDonnanEquilibrium
