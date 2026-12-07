/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyEqOfEqualRates
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyEqOfEqualRates

open Finset Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
open WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted
  (hospitalFrequency_eq_of_equal_rates)

-- Three diseases with distinct incidences; diseases `1` and `2` share the non-trigger
-- probability `1 / 4` while disease `0` has `1 / 2`. Background `t₀ = 1 / 2`.
private noncomputable def incidence : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 3, 1 / 5]

private noncomputable def noTrigger : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 4, 1 / 4]

private noncomputable def noTrigger' : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 4, 1 / 3]

private theorem hp0 : ∀ i, 0 < incidence i := by
  intro i
  fin_cases i <;> norm_num [incidence, Matrix.cons_val_two]

private theorem hp1 : ∀ i, incidence i < 1 := by
  intro i
  fin_cases i <;> norm_num [incidence, Matrix.cons_val_two]

private theorem ht0 : ∀ i, 0 ≤ noTrigger i := by
  intro i
  fin_cases i <;> norm_num [noTrigger, Matrix.cons_val_two]

private theorem ht1 : ∀ i, noTrigger i ≤ 1 := by
  intro i
  fin_cases i <;> norm_num [noTrigger, Matrix.cons_val_two]

private theorem heq : noTrigger 1 = noTrigger 2 := by
  simp [noTrigger, Matrix.cons_val_two]

private theorem groupD :
    univ.filter (fun S : Finset (Fin 3) => S.erase 0 = {1}) = {{1}, {0, 1}} := by
  decide

private theorem groupR :
    univ.filter (fun S : Finset (Fin 3) => S.erase 0 = {2}) = {{2}, {0, 2}} := by
  decide

private theorem pairedD :
    univ.filter (fun S : Finset (Fin 3) => S = {1} ∧ 0 ∉ S) = {{1}} := by
  decide

private theorem pairedR :
    univ.filter (fun S : Finset (Fin 3) => S = {2} ∧ 0 ∉ S) = {{2}} := by
  decide

private theorem complD : ({1} : Finset (Fin 3))ᶜ.erase 0 = {2} := by
  decide

private theorem complR : ({2} : Finset (Fin 3))ᶜ.erase 0 = {1} := by
  decide

private theorem compl1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by
  decide

private theorem compl01 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by
  decide

private theorem compl2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by
  decide

private theorem compl02 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by
  decide

private theorem hposd : 0 < ∑ S ∈ univ.filter (fun S => S.erase 0 = {1}),
    hospitalMass incidence (1 / 2) noTrigger S := by
  rw [groupD, Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {0, 1})]
  simp only [hospitalMass, diseaseSetProb, admissionProb, compl1, compl01,
    Finset.prod_singleton]
  rw [Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide)]
  norm_num [incidence, noTrigger, Matrix.cons_val_two]

private theorem hposr : 0 < ∑ S ∈ univ.filter (fun S => S.erase 0 = {2}),
    hospitalMass incidence (1 / 2) noTrigger S := by
  rw [groupR, Finset.sum_pair (by decide : ({2} : Finset (Fin 3)) ≠ {0, 2})]
  simp only [hospitalMass, diseaseSetProb, admissionProb, compl2, compl02,
    Finset.prod_singleton]
  rw [Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide)]
  norm_num [incidence, noTrigger, Matrix.cons_val_two]

-- The two single-disease groups with equal selective rates give equal frequencies.
example : hospitalFrequency incidence (1 / 2) noTrigger (fun S => S.erase 0 = {1}) 0 =
    hospitalFrequency incidence (1 / 2) noTrigger (fun S => S.erase 0 = {2}) 0 :=
  hospitalFrequency_eq_of_equal_rates incidence noTrigger (1 / 2) hp0 hp1 ht0 ht1
    (by norm_num) (by norm_num) 0 1 2 (by decide) (by decide) (by decide) heq hposd hposr

-- The common value is `15 / 29`, checked from the pair formula on each side.
example : hospitalFrequency incidence (1 / 2) noTrigger (fun S => S.erase 0 = {1}) 0 =
    15 / 29 := by
  rw [hospitalFrequency_eq_sum_erase incidence noTrigger (1 / 2) 0 (· = {1})]
  norm_num [pairedD, complD, incidence, noTrigger, Matrix.cons_val_two]

example : hospitalFrequency incidence (1 / 2) noTrigger (fun S => S.erase 0 = {2}) 0 =
    15 / 29 := by
  rw [hospitalFrequency_eq_sum_erase incidence noTrigger (1 / 2) 0 (· = {2})]
  norm_num [pairedR, complR, incidence, noTrigger, Matrix.cons_val_two]

-- With unequal rates (`t 1 = 1 / 4` but `t 2 = 1 / 3`) the second frequency is `11 / 21`.
example : hospitalFrequency incidence (1 / 2) noTrigger' (fun S => S.erase 0 = {2}) 0 =
    11 / 21 := by
  rw [hospitalFrequency_eq_sum_erase incidence noTrigger' (1 / 2) 0 (· = {2})]
  norm_num [pairedR, complR, incidence, noTrigger', Matrix.cons_val_two]

end DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyEqOfEqualRates
