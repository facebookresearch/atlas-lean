/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.FacilityLocation.FacilityLocationLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Domains.OperationsResearch.FacilityLocation

private noncomputable def f : Fin 2 → ℝ := ![2, 3]
private noncomputable def c : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![3, 0]]

-- Two open facilities, two customers, and half of each customer assigned to each facility.
-- Assigning each customer to its cheapest open facility lowers the cost from 9 to 6.
example :
    (∑ i : Fin 2, f i * 1) + (∑ j : Fin 2, ∑ i : Fin 2, c i j * (1 / 2)) = 9 ∧
    (∑ i : Fin 2, f i * 1) + (∑ j : Fin 2, ∑ i : Fin 2, c i j * (if i = j then 1 else 0)) = 6 := by
  norm_num [Fin.sum_univ_two, f, c]

example (j : Fin 2) : (∑ _i : Fin 2, (1 / 2 : ℝ)) = 1 ∧
    (∑ i : Fin 2, if i = j then (1 : ℝ) else 0) = 1 := by
  constructor
  · norm_num [Fin.sum_univ_two]
  · simp

-- With no facilities, even the single customer's assignment equality is impossible.
example : ¬ ∃ x : Fin 0 → Fin 1 → ℝ, ∀ j, ∑ i, x i j = 1 := by
  rintro ⟨x, h⟩
  simpa using h 0

-- At zero assignment costs, a tie may be broken either way without changing assignment cost.
example (x : Fin 2 → ℝ) : ∑ i : Fin 2, 0 * x i = 0 := by simp

private noncomputable def price : Fin 2 → ℝ := ![4, 2]
private noncomputable def share : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![1, 2]]
private noncomputable def cap : Fin 2 → ℝ := ![1, 0]

-- A cap multiplier is genuinely positive: the first facility's shares exceed its opening cost.
private theorem dual_data :
    (∀ i j, 0 ≤ share i j) ∧ (∀ i, 0 ≤ cap i) ∧
    (∀ i j, price j - share i j ≤ c i j) ∧ (∀ i, ∑ j, share i j ≤ f i + cap i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [share]
  · intro i
    fin_cases i <;> norm_num [cap]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [price, share, c]
  · intro i
    fin_cases i <;> norm_num [share, f, cap, Fin.sum_univ_two]

example : (∑ j, price j) - ∑ i, cap i = 5 := by
  norm_num [price, cap, Fin.sum_univ_two]

-- Client: the all-open integer point with diagonal assignments is at most 1-suboptimal.
example :
    let integral (y : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) :=
      ((∀ i, 0 ≤ y i) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
        (∀ i j, x i j ≤ y i) ∧ ∀ i, y i ≤ 1) ∧
        (∀ i, y i = 0 ∨ y i = 1)
    let opt : EReal := ⨅ y, ⨅ x, ⨅ (_ : integral y x ∧ ∀ i j, x i j = 0 ∨ x i j = 1),
      (((∑ i, f i * y i) + ∑ j, ∑ i, c i j * x i j : ℝ) : EReal)
    6 - opt.toReal ≤ 1 := by
  intro integral opt
  have hf (i : Fin 2) : 0 ≤ f i := by fin_cases i <;> norm_num [f]
  have hc (i j : Fin 2) : 0 ≤ c i j := by fin_cases i <;> fin_cases j <;> norm_num [c]
  obtain ⟨hcorr, _, _, _, _, hdual⟩ := uncapacitated_facility_location_lp_bounds f c hf hc
  let x (i j : Fin 2) : ℝ := if i = j then 1 else 0
  have hint := (hcorr (fun _ => 1) x).mpr ⟨Finset.univ, id,
    fun _ => Finset.mem_univ _, by simp, fun _ _ => rfl, by
      norm_num [x, f, c, Fin.sum_univ_two]⟩
  obtain ⟨hw, hz, hvc, hwf⟩ := dual_data
  have hg := ((hdual price share cap hw hz hvc hwf).2 _ _ hint).2
  change (∑ i : Fin 2, f i * 1) + (∑ j : Fin 2, ∑ i : Fin 2, c i j * x i j) - opt.toReal ≤
    (∑ i : Fin 2, f i * 1) + (∑ j : Fin 2, ∑ i : Fin 2, c i j * x i j) -
      ((∑ j, price j) - ∑ i, cap i) at hg
  norm_num [x, f, c, price, cap, Fin.sum_univ_two] at hg
  exact sub_le_iff_le_add.mpr hg

end Domains.OperationsResearch.FacilityLocation
