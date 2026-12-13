/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AgeImmunityControlReproduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for reproduction with age and immunity structure

Concrete two-age equilibria exercise
`WantedExt.Biology.AgeImmunityControlReproductionWanted.controlReproductionNumber_eq`,
including positive aging, empty immunity classes, and the no-vaccination refinement.

Source: R. M. Carlsson, L. M. Childs, Z. Feng, J. W. Glasser, J. M. Heffernan, J. Li and
G. Röst, "Modeling the waning and boosting of immunity from infection or vaccination",
Journal of Theoretical Biology (2020), Sections 2.1–2.2, Section 3.2, Theorem 1,
and Appendix B, https://doi.org/10.1016/j.jtbi.2020.110265.
-/

namespace DomainsTest.Biology.AgeImmunityControlReproduction

open WantedExt.Biology.AgeImmunityControlReproductionWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

private def aging (k : Fin 2) : ℝ := if k = 0 then 1 else 0
private def death (k : Fin 2) : ℝ := if k = 0 then 0 else 1
private def contacts (_ : Fin 2) : ℝ := 1
private def unitRate (_ : Fin 4) (_ : Fin 2) : ℝ := 1
private def waning (_ : Fin 5) (_ : Fin 2) : ℝ := 0
private def noVaccination (_ : Fin 4) (_ : Fin 2) : ℝ := 0
private def naivePopulation (i : Fin 5) (_ : Fin 2) : ℝ := if i = 0 then 1 else 0
private def vaccination (j : Fin 4) (k : Fin 2) : ℝ := if j = 0 ∧ k = 0 then 1 else 0
private def vaccinatedPopulation (i : Fin 5) (_ : Fin 2) : ℝ :=
  (if i = 0 then 1 else 0) + (if i = 3 then 1 else 0)
private def vaccinatedSusceptibility (j : Fin 4) (_ : Fin 2) : ℝ := if j = 3 then 2 else 1

private theorem initial_interval : Finset.Ico (0 : Fin 2) 1 = {0} := by decide

private theorem naive_equilibrium :
    IsDiseaseFreeEquilibrium aging death aging waning noVaccination naivePopulation := by
  intro i k
  fin_cases i <;> fin_cases k <;>
    norm_num [diseaseFreeBalance, agingInflow, agePopulation, aging, death, waning,
      noVaccination, naivePopulation, Fin.sum_univ_succ]

private theorem naive_result :
    R0 (infectionMatrix contacts unitRate unitRate naivePopulation)
        (transferMatrix aging death unitRate) =
      ∑ j, ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution aging death contacts unitRate unitRate unitRate naivePopulation j k m ∧
    (∀ j k m, naivePopulation j.castSucc k = 0 →
      ageContribution aging death contacts unitRate unitRate unitRate naivePopulation j k m = 0) ∧
    (∀ i k, i ≠ 0 → naivePopulation i k = 0) ∧
    R0 (infectionMatrix contacts unitRate unitRate naivePopulation)
        (transferMatrix aging death unitRate) =
      R0 (basicInfectionMatrix contacts unitRate unitRate naivePopulation)
        (basicTransferMatrix aging death unitRate) ∧
    R0 (infectionMatrix contacts unitRate unitRate naivePopulation)
        (transferMatrix aging death unitRate) =
      ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution aging death contacts unitRate unitRate unitRate naivePopulation 0 k m := by
  have h := controlReproductionNumber_eq 1 aging death aging contacts unitRate unitRate
    unitRate waning noVaccination naivePopulation
    (by intro k; fin_cases k <;> norm_num [aging])
    (by intro k; fin_cases k <;> norm_num [death])
    (by intro k; fin_cases k <;> norm_num [aging])
    (by intro k; norm_num [contacts])
    (by intro j k; norm_num [unitRate])
    (by intro j k; norm_num [unitRate])
    (by intro j k; norm_num [unitRate])
    (by intro i k; norm_num [waning])
    (by intro j k; norm_num [noVaccination])
    (by intro i k; unfold naivePopulation; split_ifs <;> norm_num)
    (by norm_num [aging, Fin.last])
    (by intro k; rfl)
    (by intro j k; fin_cases k <;> norm_num [aging, death, unitRate])
    (by norm_num [contactPopulation, agePopulation, contacts, naivePopulation,
      Fin.sum_univ_succ]) naive_equilibrium
  have hRefinement := h.2.2 (by intro j k; rfl)
    (by intro i k hi; fin_cases k <;> norm_num [aging, death, waning])
  exact ⟨h.1, h.2.1, hRefinement⟩

example : aging 0 = 1 ∧
    ageContribution aging death contacts unitRate unitRate unitRate naivePopulation 0 0 1 =
      1 / 8 := by
  constructor
  · norm_num [aging]
  · simp only [ageContribution, residenceTime, agingSurvival]
    rw [initial_interval]
    norm_num [contactPopulation, agePopulation, aging, death, contacts, unitRate,
      naivePopulation, Fin.sum_univ_succ]

example : R0 (infectionMatrix contacts unitRate unitRate naivePopulation)
    (transferMatrix aging death unitRate) = 5 / 8 := by
  have h := naive_result.1
  norm_num [Fin.sum_univ_succ, Finset.sum_filter, ageContribution, residenceTime,
    agingSurvival, contactPopulation, agePopulation, aging, death, contacts, unitRate,
    naivePopulation] at h
  rw [initial_interval] at h
  norm_num at h
  exact h

example : ageContribution aging death contacts unitRate unitRate unitRate naivePopulation
    2 0 1 = 0 :=
  naive_result.2.1 2 0 1 (by norm_num [naivePopulation])

example : (∀ i k, i ≠ 0 → naivePopulation i k = 0) ∧
    R0 (infectionMatrix contacts unitRate unitRate naivePopulation)
        (transferMatrix aging death unitRate) =
      R0 (basicInfectionMatrix contacts unitRate unitRate naivePopulation)
        (basicTransferMatrix aging death unitRate) :=
  ⟨naive_result.2.2.1, naive_result.2.2.2.1⟩

example : R0 (infectionMatrix contacts unitRate unitRate naivePopulation)
    (transferMatrix aging death unitRate) =
      ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution aging death contacts unitRate unitRate unitRate naivePopulation 0 k m :=
  naive_result.2.2.2.2

private theorem vaccinated_equilibrium :
    IsDiseaseFreeEquilibrium aging death aging waning vaccination vaccinatedPopulation := by
  intro i k
  fin_cases i <;> fin_cases k <;>
    norm_num [diseaseFreeBalance, agingInflow, agePopulation, aging, death, waning,
      vaccination, vaccinatedPopulation, Finset.sum_add_distrib, Fin.sum_univ_succ]

example : vaccination 0 0 = 1 ∧ vaccinatedPopulation 3 0 = 1 ∧
    R0 (infectionMatrix contacts vaccinatedSusceptibility unitRate vaccinatedPopulation)
      (transferMatrix aging death unitRate) = 15 / 16 := by
  have h := controlReproductionNumber_eq 1 aging death aging contacts
    vaccinatedSusceptibility unitRate unitRate waning vaccination vaccinatedPopulation
    (by intro k; fin_cases k <;> norm_num [aging])
    (by intro k; fin_cases k <;> norm_num [death])
    (by intro k; fin_cases k <;> norm_num [aging])
    (by intro k; norm_num [contacts])
    (by intro j k; unfold vaccinatedSusceptibility; split_ifs <;> norm_num)
    (by intro j k; norm_num [unitRate])
    (by intro j k; norm_num [unitRate])
    (by intro i k; norm_num [waning])
    (by intro j k; unfold vaccination; split_ifs <;> norm_num)
    (by intro i k; unfold vaccinatedPopulation; split_ifs <;> norm_num)
    (by norm_num [aging, Fin.last])
    (by intro k; rfl)
    (by intro j k; fin_cases k <;> norm_num [aging, death, unitRate])
    (by norm_num [contactPopulation, agePopulation, contacts, vaccinatedPopulation,
      Finset.sum_add_distrib, Fin.sum_univ_succ]) vaccinated_equilibrium
  have hFormula := h.1
  norm_num [Fin.sum_univ_succ, Finset.sum_filter, ageContribution, residenceTime,
    agingSurvival, contactPopulation, agePopulation, aging, death, contacts, unitRate,
    vaccinatedPopulation, vaccinatedSusceptibility,
    Finset.sum_add_distrib] at hFormula
  rw [initial_interval] at hFormula
  norm_num at hFormula
  exact ⟨by norm_num [vaccination], by norm_num [vaccinatedPopulation], hFormula⟩

end DomainsTest.Biology.AgeImmunityControlReproduction
