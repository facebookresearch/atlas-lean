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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Domains.OperationsResearch.FacilityLocation

private noncomputable def f : Fin 2 → ℝ := ![2, 3]
private noncomputable def c : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![3, 0]]

private theorem f_nonneg (i : Fin 2) : 0 ≤ f i := by fin_cases i <;> norm_num [f]
private theorem c_nonneg (i j : Fin 2) : 0 ≤ c i j := by fin_cases i <;> fin_cases j <;> norm_num [c]

private theorem both_open_mixed (x : Fin 2 → Fin 2 → ℝ)
    (hn : ∀ i j, 0 ≤ x i j) (hs : ∀ j, ∑ i, x i j = 1) (hb : ∀ i j, x i j ≤ 1) :
    MixedFeasible (fun _ => 1) x where
  relaxed :=
    { opening_nonneg := by simp
      assignment_nonneg := hn
      assignment_sum := hs
      assignment_le_opening := hb
      opening_le_one := by simp }
  opening_binary := by simp

-- Client: no facility can serve the single customer, so the optimum is +∞.
example : opt (fun _ : Fin 0 => 0) (fun (_ : Fin 0) (_ : Fin 1) => 0) IntegralFeasible = ⊤ := by
  exact (uncapacitated_facility_location_lp_bounds (fun _ : Fin 0 => 0)
    (fun (_ : Fin 0) (_ : Fin 1) => 0) (fun _ => le_rfl) (fun _ _ => le_rfl)).2.1 inferInstance

-- Client: split each customer equally between the two open facilities, at cost 9.
-- The theorem gives a binary assignment with the same openings costing at most 9.
example : ∃ xr : Fin 2 → Fin 2 → ℝ, IntegralFeasible (fun _ => 1) xr ∧
    cost f c (fun _ => 1) xr ≤ 9 := by
  let half (_ _ : Fin 2) : ℝ := 1 / 2
  have hm := both_open_mixed half (by intro; norm_num [half])
    (by intro; norm_num [half, Fin.sum_univ_two]) (by intro; norm_num [half])
  have hc : cost f c (fun _ => 1) half = 9 := by
    rw [cost_apply]
    norm_num [half, f, c, Fin.sum_univ_two]
  obtain ⟨xr, hr, hcost⟩ :=
    (uncapacitated_facility_location_lp_bounds f c f_nonneg c_nonneg).2.2.1 _ half hm
  exact ⟨xr, hr, hc ▸ hcost⟩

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

private theorem fixture_dual_value : (∑ j, price j) - ∑ i, cap i = 5 := by
  norm_num [price, cap, Fin.sum_univ_two]

private def diagonal (i j : Fin 2) : ℝ := if i = j then 1 else 0

private theorem diagonal_integral : IntegralFeasible (fun _ => 1) diagonal where
  mixed := both_open_mixed diagonal
    (fun i j => by by_cases h : i = j <;> simp [diagonal, h])
    (by simp [diagonal]) (fun i j => by by_cases h : i = j <;> simp [diagonal, h])
  assignment_binary := fun i j => by by_cases h : i = j <;> simp [diagonal, h]

private theorem diagonal_cost : cost f c (fun _ => 1) diagonal = 6 := by
  rw [cost_apply]
  norm_num [diagonal, f, c, Fin.sum_univ_two]

-- On the two assignment equalities, cost minus 6 is
-- 2 * (y₀ - x₀₀) + 3 * (y₁ - x₁₁) + x₀₁, a sum of nonnegative terms.
private theorem fixture_relaxed_cost_ge_six {y : Fin 2 → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (h : RelaxedFeasible y x) : 6 ≤ cost f c y x := by
  have h₀ := h.assignment_sum 0
  have h₁ := h.assignment_sum 1
  rw [Fin.sum_univ_two] at h₀ h₁
  simp [cost_apply, f, c, Fin.sum_univ_two]
  linarith only [h₀, h₁, h.assignment_le_opening 0 0, h.assignment_le_opening 1 1,
    h.assignment_nonneg 0 1]

private theorem fixture_opt_eq_six {P : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Prop}
    (hRelax : ∀ {y x}, P y x → RelaxedFeasible y x) (hDiag : P (fun _ => 1) diagonal) :
    opt f c P = ((6 : ℝ) : EReal) := by
  rw [opt_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_)
  · rw [← diagonal_cost]
    exact iInf_le_of_le _ (iInf₂_le _ hDiag)
  · exact EReal.coe_le_coe_iff.mpr (fixture_relaxed_cost_ge_six (hRelax h))

-- Independent check: both optima are 6, so the dual value 5 is a valid lower bound.
-- The integer witness actually has zero suboptimality; the dual certifies at most 1.
example :
    (↑((∑ j, price j) - ∑ i, cap i) : EReal) ≤ opt f c RelaxedFeasible ∧
    cost f c (fun _ => 1) diagonal - (opt f c IntegralFeasible).toReal = 0 ∧
    cost f c (fun _ => 1) diagonal - ((∑ j, price j) - ∑ i, cap i) = 1 := by
  rw [fixture_opt_eq_six (fun h => h) diagonal_integral.mixed.relaxed,
    fixture_opt_eq_six (fun h => h.mixed.relaxed) diagonal_integral,
    diagonal_cost, fixture_dual_value, EReal.toReal_coe]
  norm_num [EReal.coe_le_coe_iff]

-- Client: the all-open integer point with diagonal assignments is at most 1-suboptimal.
example : 6 - (opt f c IntegralFeasible).toReal ≤ 1 := by
  obtain ⟨_, _, _, _, _, hdual⟩ := uncapacitated_facility_location_lp_bounds f c f_nonneg c_nonneg
  obtain ⟨hw, hz, hvc, hwf⟩ := dual_data
  have hg := ((hdual price share cap hw hz hvc hwf).2 _ _ diagonal_integral).2
  rw [diagonal_cost, fixture_dual_value] at hg
  linarith only [hg]

end Domains.OperationsResearch.FacilityLocation
