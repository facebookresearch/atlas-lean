/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyTables
import Mathlib.Tactic.NormNum

/-!
# Tests for the spurious difference of either sign

The difference between the two groups changes sign between the two choices of the non-trigger
probabilities. The four admitted frequencies that `hospitalFrequency_tables` compares are computed
exactly, and so is the frequency of disease `0` in both groups when every person is admitted.
-/

namespace DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyTables

open Finset Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
open WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted (hospitalFrequency_tables)

-- The two groups and their members with disease `0`, listed by evaluation.
private theorem groupD :
    univ.filter (fun S : Finset (Fin 3) => 1 ∈ S) = {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by
  decide

private theorem groupD0 :
    univ.filter (fun S : Finset (Fin 3) => 1 ∈ S ∧ 0 ∈ S) = {{0, 1}, {0, 1, 2}} := by
  decide

private theorem groupR : univ.filter (fun S : Finset (Fin 3) => 2 ∈ S ∧ 1 ∉ S) = {{2}, {0, 2}} := by
  decide

private theorem groupR0 :
    univ.filter (fun S : Finset (Fin 3) => (2 ∈ S ∧ 1 ∉ S) ∧ 0 ∈ S) = {{0, 2}} := by
  decide

-- The complements of the six sets that occur.
private theorem compl1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide

private theorem compl01 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide

private theorem compl12 : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide

private theorem compl012 : ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ := by decide

private theorem compl2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide

private theorem compl02 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide

-- The difference between the two groups changes sign between the two choices of `t`.
example :
    (hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 -
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0) *
      (hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0 -
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0) <
      0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr hospitalFrequency_tables.1)
    (sub_pos.mpr hospitalFrequency_tables.2)

-- The four frequencies are `8161 / 149781 ≈ 0.0545` and `117 / 2057 ≈ 0.0569` for
-- `t = (0.95, 0.95, 0.95)`, and `4173 / 48793 ≈ 0.0855` and `24 / 509 ≈ 0.0472` for
-- `t = (0.85, 0.95, 0.80)`.
example :
    hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 =
        8161 / 149781 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 =
        117 / 2057 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0 =
        4173 / 48793 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 =
        24 / 509 := by
  simp (disch := decide) only [hospitalFrequency, groupD, groupD0, groupR, groupR0, sum_insert,
    sum_singleton, hospitalMass, diseaseSetProb, admissionProb, compl1, compl01, compl12, compl012,
    compl2, compl02, prod_insert, prod_singleton, prod_empty]
  norm_num [Matrix.cons_val_two]

-- With `t₀ = 0` every admission probability is `1`, so the admitted frequency is the population
-- frequency: whatever `t`, disease `0` has frequency `3 / 100`, its incidence, in both groups.
example (t : Fin 3 → ℝ) :
    hospitalFrequency ![0.03, 0.01, 0.1] 0 t (fun S => 1 ∈ S) 0 = 3 / 100 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 0 t (fun S => 2 ∈ S ∧ 1 ∉ S) 0 = 3 / 100 := by
  simp (disch := decide) only [hospitalFrequency, groupD, groupD0, groupR, groupR0, sum_insert,
    sum_singleton, hospitalMass, diseaseSetProb, admissionProb, compl1, compl01, compl12, compl012,
    compl2, compl02, prod_insert, prod_singleton, prod_empty, zero_mul, sub_zero, mul_one]
  norm_num [Matrix.cons_val_two]

end DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyTables
