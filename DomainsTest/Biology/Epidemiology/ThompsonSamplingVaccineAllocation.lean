/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ThompsonSamplingVaccineAllocation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Thompson-sampling vaccine allocation

Three regions have positive symmetric mobility, unequal vaccination costs and mixed loss signs.
The examples exercise the allocation theorem, caps, budget limits, ties, uncontrolled regions,
observations and rolling-window expiration.

## References

D. Rey, A. W. Hammad and M. Saberi, "Vaccine allocation policy optimization and budget
sharing mechanism using Thompson sampling", arXiv:2109.10004 (2021), §§3.2 and 4,
https://doi.org/10.48550/arXiv.2109.10004; published as "Vaccine allocation policy optimization
and budget sharing mechanism using reinforcement learning", Omega 115 (2023), 102783,
https://doi.org/10.1016/j.omega.2022.102783.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted

namespace DomainsTest.Biology.Epidemiology.ThompsonSamplingVaccineAllocation

private noncomputable def parameters : Parameters 3 where
  population := fun _ => 6
  neighbors := fun _ => Finset.univ
  flow := fun _ _ => 1
  beta := ![0, 2, 3]
  gamma := fun _ => 1
  mortality := fun _ => 1 / 4
  cost := ![1, 2, 3]

private theorem parameters_admissible : Admissible parameters := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [parameters, Fin.sum_univ_succ]
  · intro i j
    norm_num [parameters]
  · intro i j
    norm_num [flowRate, parameters, Fin.sum_univ_succ]
  · intro i
    norm_num [mobilityRatio, parameters, Fin.sum_univ_succ]

private noncomputable def compartments : State 3 :=
  (fun _ => 1 / 4, fun _ => 1 / 2, fun _ => 1 / 8)

private theorem compartments_valid : ValidState compartments := by
  intro i
  norm_num [compartments, deaths]

private noncomputable def efficiencies : Fin 3 → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩

private noncomputable def history : History 3 1 := fun _ =>
  (fun _ => 1 / 2, ![1 / 4, 1 / 8, 0], ![1, 2, 0])

private theorem history_valid : ValidHistory parameters Finset.univ history := by
  constructor
  · intro j i
    fin_cases i <;> norm_num [history]
  · intro i
    fin_cases i <;> norm_num [rollingCap, turnover, parameters, history, Fin.sum_univ_succ,
      Finset.sum_filter]

example : loss parameters Finset.univ compartments (fun _ => 1 / 2) 0 = -1 / 8 ∧
    loss parameters Finset.univ compartments (fun _ => 1 / 2) 1 = 0 ∧
    loss parameters Finset.univ compartments (fun _ => 1 / 2) 2 = 1 / 16 := by
  norm_num [loss, parameters, compartments, flowRate, mobilityRatio, Fin.sum_univ_succ]

example : ∃ κ : Kernel (History 3 1) (Round 3), IsMarkovKernel κ ∧
    (∀ h, κ h = roundLaw parameters Finset.univ efficiencies compartments 1 h) ∧
    ∀ η : Fin 3 → ℝ,
      Feasible parameters Finset.univ (rollingCap parameters history) 1
        (allocation parameters Finset.univ compartments η (rollingCap parameters history) 1) ∧
      ∀ y, Feasible parameters Finset.univ (rollingCap parameters history) 1 y →
        objective Finset.univ (loss parameters Finset.univ compartments η)
          (allocation parameters Finset.univ compartments η (rollingCap parameters history) 1) ≤
        objective Finset.univ (loss parameters Finset.univ compartments η) y := by
  obtain ⟨κ, hκ, heq, hpolicy⟩ :=
    (exists_thompsonSampling_allocation parameters parameters_admissible Finset.univ efficiencies).2
      1 (fun _ => compartments) (fun _ => 1) measurable_const measurable_const
  refine ⟨κ, hκ, heq, fun η => ?_⟩
  have h := hpolicy history history_valid compartments_valid (by norm_num) η
  exact ⟨h.2.1, h.2.2.1⟩

example : fill parameters ![-3, 0, 2] ![1 / 2, 3 / 4, 1] [0, 1, 2] 2 = ![1 / 2, 0, 0] := by
  ext i
  fin_cases i <;> norm_num [fill, parameters, Function.update_apply]

example : fill parameters ![-3, -2, 1] ![1 / 2, 3 / 4, 1] [0, 1, 2] 1 = ![1 / 2, 1 / 4, 0] := by
  ext i
  fin_cases i <;> norm_num [fill, parameters, Function.update_apply]

example : fill parameters ![-1, -2, 1] ![1 / 2, 3 / 4, 1] [0, 1, 2] 1 = ![1 / 2, 1 / 4, 0] ∧
    fill parameters ![-1, -2, 1] ![1 / 2, 3 / 4, 1] [1, 0, 2] 1 = ![0, 1 / 2, 0] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [fill, parameters, Function.update_apply]

example : fill parameters ![-3, -2, -1] ![1 / 2, 3 / 4, 1] [0, 1] 3 = ![1 / 2, 3 / 4, 0] := by
  ext i
  fin_cases i <;> norm_num [fill, parameters, Function.update_apply]

example : successes history 0 = 2 ∧ failures history 0 = 1 ∧
    successes history 1 = 1 ∧ failures history 1 = 2 ∧
    successes history 2 = 1 ∧ failures history 2 = 1 := by
  norm_num [successes, failures, history, Fin.sum_univ_succ]

example : rollingCap parameters history 0 = 3 / 4 ∧
    rollingCap parameters history 1 = 7 / 8 ∧ rollingCap parameters history 2 = 1 := by
  norm_num [rollingCap, turnover, parameters, history, Fin.sum_univ_succ, Finset.sum_filter]

example : rollingCap parameters (Fin.snoc (Fin.snoc history
      ((fun _ => 1 / 2), ![1 / 2, 1 / 4, 0], ![2, 1, 0]))
      ((fun _ => 1 / 2), ![1 / 4, 1 / 4, 0], ![0, 2, 1])) 0 = 1 / 4 ∧
    rollingCap parameters (Fin.snoc (Fin.snoc history
      ((fun _ => 1 / 2), ![1 / 2, 1 / 4, 0], ![2, 1, 0]))
      ((fun _ => 1 / 2), ![1 / 4, 1 / 4, 0], ![0, 2, 1])) 1 = 1 / 2 := by
  norm_num [rollingCap, turnover, parameters, history, Fin.sum_univ_succ, Finset.sum_filter,
    Fin.snoc]

example (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ i, Integrable (fun η => η i) μ)
    (hmean : ∀ i, ∫ η, η i ∂μ = (1 / 2 : ℝ))
    (hrange : ∀ᵐ η ∂μ, ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) :
    (∫ η, susceptibleCount parameters Finset.univ compartments η ![1 / 2, 1 / 4, 0] ∂μ) =
      1 / 16 := by
  have hx : Feasible parameters Finset.univ (fun _ => 1) 1 ![1 / 2, 1 / 4, 0] := by
    constructor
    · intro i _
      fin_cases i <;> norm_num
    · constructor
      · simp
      · norm_num [parameters, Fin.sum_univ_succ]
  have h := (exists_thompsonSampling_allocation parameters parameters_admissible
    Finset.univ efficiencies).1 compartments compartments_valid μ inferInstance hint
    hmean hrange (fun _ => 1) 1 ![1 / 2, 1 / 4, 0] hx
  rw [h.1]
  norm_num [susceptibleCount, sirdStep, exchange, vaccinated, objective, loss,
    parameters, compartments, efficiencies, flowRate, mobilityRatio, Fin.sum_univ_succ]

example : successes (Fin.snoc history
      ((fun _ => 1 / 2), ![1 / 2, 1 / 4, 0], ![0, 1, 2])) 0 = 2 ∧
    successes (Fin.snoc history
      ((fun _ => 1 / 2), ![1 / 2, 1 / 4, 0], ![0, 1, 2])) 1 = 2 ∧
    failures (Fin.snoc history
      ((fun _ => 1 / 2), ![1 / 2, 1 / 4, 0], ![0, 1, 2])) 2 = 2 := by
  simp only [successes, failures, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, history]
  norm_num [Fin.sum_univ_succ]

private theorem allocation_eq : allocation parameters Finset.univ compartments (fun _ => 1 / 2)
    (rollingCap parameters history) 1 = ![3 / 4, 0, 0] := by
  classical
  have hloss : loss parameters Finset.univ compartments (fun _ => 1 / 2) =
      ![-1 / 8, 0, 1 / 16] := by
    ext i
    fin_cases i <;> norm_num [loss, parameters, compartments, flowRate, mobilityRatio,
      Fin.sum_univ_succ]
  have hcap : rollingCap parameters history = ![3 / 4, 7 / 8, 1] := by
    ext i
    fin_cases i <;> norm_num [rollingCap, turnover, parameters, history, Fin.sum_univ_succ,
      Finset.sum_filter]
  obtain ⟨κ, hκ, heq, hpolicy⟩ :=
    (exists_thompsonSampling_allocation parameters parameters_admissible Finset.univ efficiencies).2
      1 (fun _ => compartments) (fun _ => 1) measurable_const measurable_const
  have hpair := (hpolicy history history_valid compartments_valid (by norm_num)
    (fun _ => 1 / 2)).1
  have hnodup : (ratioOrder parameters Finset.univ
      (loss parameters Finset.univ compartments (fun _ => 1 / 2))).Nodup := by
    simpa [ratioOrder] using (Finset.univ : Finset (Fin 3)).nodup_toList
  have hperm : (ratioOrder parameters Finset.univ
      (loss parameters Finset.univ compartments (fun _ => 1 / 2))).Perm [0, 1, 2] := by
    apply (List.perm_ext_iff_of_nodup hnodup (by decide)).mpr
    intro i
    fin_cases i <;> simp [ratioOrder]
  have hsort : ratioOrder parameters Finset.univ
      (loss parameters Finset.univ compartments (fun _ => 1 / 2)) = [0, 1, 2] := by
    apply List.Perm.eq_of_pairwise ?_ hpair ?_ hperm
    · intro a b _ _ hab hba
      rw [hloss] at hab hba
      fin_cases a <;> fin_cases b <;>
        solve | rfl | norm_num [parameters] at hab | norm_num [parameters] at hba
    · simp only [hloss]
      norm_num [parameters]
  rw [allocation, hsort, hloss, hcap]
  ext i
  fin_cases i <;> norm_num [fill, parameters, Function.update_apply]

example (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ i, Integrable (fun η => η i) μ)
    (hmean : ∀ i, ∫ η, η i ∂μ = (1 / 2 : ℝ))
    (hrange : ∀ᵐ η ∂μ, ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y, Feasible parameters Finset.univ (rollingCap parameters history) 1 y →
      (∫ η, susceptibleCount parameters Finset.univ compartments η ![3 / 4, 0, 0] ∂μ) ≤
        ∫ η, susceptibleCount parameters Finset.univ compartments η y ∂μ := by
  obtain ⟨κ, hκ, heq, hpolicy⟩ :=
    (exists_thompsonSampling_allocation parameters parameters_admissible Finset.univ efficiencies).2
      1 (fun _ => compartments) (fun _ => 1) measurable_const measurable_const
  have hp := hpolicy history history_valid compartments_valid (by norm_num) (fun _ => 1 / 2)
  have h := (exists_thompsonSampling_allocation parameters parameters_admissible
    Finset.univ efficiencies).1 compartments compartments_valid μ inferInstance hint
    hmean hrange (rollingCap parameters history) 1
    (allocation parameters Finset.univ compartments (fun _ => 1 / 2)
      (rollingCap parameters history) 1) hp.2.1
  simpa only [allocation_eq] using h.2.mpr hp.2.2.1

example : ValidHistory parameters Finset.univ
      (Fin.snoc history ((fun _ => 1 / 2), ![3 / 4, 0, 0], ![1, 2, 0])) ∧
    (∀ i, successes (Fin.snoc history
      ((fun _ => 1 / 2), ![3 / 4, 0, 0], ![1, 2, 0])) i = (![3, 1, 1] : Fin 3 → ℕ) i) ∧
    (∀ i, failures (Fin.snoc history
      ((fun _ => 1 / 2), ![3 / 4, 0, 0], ![1, 2, 0])) i = (![1, 3, 1] : Fin 3 → ℕ) i) := by
  obtain ⟨κ, hκ, heq, hpolicy⟩ :=
    (exists_thompsonSampling_allocation parameters parameters_admissible Finset.univ efficiencies).2
      1 (fun _ => compartments) (fun _ => 1) measurable_const measurable_const
  have h := (hpolicy history history_valid compartments_valid (by norm_num)
    (fun _ => 1 / 2)).2.2.2 ![1, 2, 0]
  rw [allocation_eq] at h
  refine ⟨h.1, ?_, ?_⟩
  · intro i
    rw [h.2.1 i]
    fin_cases i <;> norm_num [successes, history, Fin.sum_univ_succ]
  · intro i
    rw [h.2.2 i]
    fin_cases i <;> norm_num [failures, history, Fin.sum_univ_succ]

example : loss parameters {0, 1} compartments (fun _ => 1 / 2) 0 = -5 / 48 ∧
    loss parameters {0, 1} compartments (fun _ => 1 / 2) 1 = 1 / 48 := by
  norm_num [loss, parameters, compartments, flowRate, mobilityRatio, Fin.sum_univ_succ]

example : ∃ κ : Kernel (History 3 1) (Round 3), IsMarkovKernel κ ∧
    (∀ h, κ h = roundLaw parameters {0, 1} efficiencies compartments 1 h) ∧
    ∀ η : Fin 3 → ℝ,
      let x := allocation parameters {0, 1} compartments η (rollingCap parameters history) 1
      x 2 = 0 ∧ Feasible parameters {0, 1} (rollingCap parameters history) 1 x ∧
      ∀ y, Feasible parameters {0, 1} (rollingCap parameters history) 1 y →
        objective {0, 1} (loss parameters {0, 1} compartments η) x ≤
        objective {0, 1} (loss parameters {0, 1} compartments η) y := by
  have hh : ValidHistory parameters {0, 1} history := by
    refine ⟨?_, history_valid.2⟩
    intro j i
    fin_cases i <;> norm_num [history]
  obtain ⟨κ, hκ, heq, hpolicy⟩ :=
    (exists_thompsonSampling_allocation parameters parameters_admissible {0, 1} efficiencies).2
      1 (fun _ => compartments) (fun _ => 1) measurable_const measurable_const
  refine ⟨κ, hκ, heq, fun η => ?_⟩
  have h := hpolicy history hh compartments_valid (by norm_num) η
  exact ⟨h.2.1.2.1 2 (by norm_num), h.2.1, h.2.2.1⟩

end DomainsTest.Biology.Epidemiology.ThompsonSamplingVaccineAllocation
