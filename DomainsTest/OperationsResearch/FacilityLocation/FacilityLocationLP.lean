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

private theorem fixture_dual_value : (∑ j, price j) - ∑ i, cap i = 5 := by
  norm_num [price, cap, Fin.sum_univ_two]

private def FixtureRelaxed (y : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
    (∀ i j, x i j ≤ y i) ∧ ∀ i, y i ≤ 1

private def FixtureIntegral (y : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) : Prop :=
  (FixtureRelaxed y x ∧ ∀ i, y i = 0 ∨ y i = 1) ∧ ∀ i j, x i j = 0 ∨ x i j = 1

private noncomputable def fixtureCost (y : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (∑ i, f i * y i) + ∑ j, ∑ i, c i j * x i j

private noncomputable def fixtureOpt (P : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Prop) : EReal :=
  ⨅ y, ⨅ x, ⨅ (_ : P y x), (fixtureCost y x : EReal)

private def diagonal (i j : Fin 2) : ℝ := if i = j then 1 else 0

private theorem diagonal_integral : FixtureIntegral (fun _ => 1) diagonal := by
  refine ⟨⟨⟨by simp, ?_, by simp [diagonal], ?_, by simp⟩, by simp⟩, ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [diagonal, h]
  · intro i j
    by_cases h : i = j <;> simp [diagonal, h]
  · intro i j
    by_cases h : i = j <;> simp [diagonal, h]

private theorem diagonal_cost : fixtureCost (fun _ => 1) diagonal = 6 := by
  norm_num [fixtureCost, diagonal, f, c, Fin.sum_univ_two]

-- On the two assignment equalities, cost minus 6 is
-- 2 * (y₀ - x₀₀) + 3 * (y₁ - x₁₁) + x₀₁, a sum of nonnegative terms.
private theorem fixture_relaxed_cost_ge_six {y : Fin 2 → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (h : FixtureRelaxed y x) : 6 ≤ fixtureCost y x := by
  obtain ⟨_, hnonneg, hsum, hlink, _⟩ := h
  have h₀ := hsum 0
  have h₁ := hsum 1
  rw [Fin.sum_univ_two] at h₀ h₁
  simp [fixtureCost, f, c, Fin.sum_univ_two]
  linarith only [h₀, h₁, hlink 0 0, hlink 1 1, hnonneg 0 1]

private theorem fixture_opt_eq_six {P : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Prop}
    (hRelax : ∀ {y x}, P y x → FixtureRelaxed y x) (hDiag : P (fun _ => 1) diagonal) :
    fixtureOpt P = ((6 : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_)
  · rw [← diagonal_cost]
    exact iInf_le_of_le _ (iInf₂_le _ hDiag)
  · exact EReal.coe_le_coe_iff.mpr (fixture_relaxed_cost_ge_six (hRelax h))

-- Independent check: both optima are 6, so the dual value 5 is a valid lower bound.
-- The integer witness actually has zero suboptimality; the dual certifies at most 1.
example :
    (↑((∑ j, price j) - ∑ i, cap i) : EReal) ≤ fixtureOpt FixtureRelaxed ∧
    fixtureCost (fun _ => 1) diagonal - (fixtureOpt FixtureIntegral).toReal = 0 ∧
    fixtureCost (fun _ => 1) diagonal - ((∑ j, price j) - ∑ i, cap i) = 1 := by
  rw [fixture_opt_eq_six (fun h => h) diagonal_integral.1.1,
    fixture_opt_eq_six (fun h => h.1.1) diagonal_integral,
    diagonal_cost, fixture_dual_value, EReal.toReal_coe]
  norm_num [EReal.coe_le_coe_iff]

-- Client: the all-open integer point with diagonal assignments is at most 1-suboptimal.
example : 6 - (fixtureOpt FixtureIntegral).toReal ≤ 1 := by
  have hf (i : Fin 2) : 0 ≤ f i := by fin_cases i <;> norm_num [f]
  have hc (i j : Fin 2) : 0 ≤ c i j := by fin_cases i <;> fin_cases j <;> norm_num [c]
  obtain ⟨_, _, _, _, _, hdual⟩ := uncapacitated_facility_location_lp_bounds f c hf hc
  obtain ⟨hw, hz, hvc, hwf⟩ := dual_data
  have hg := ((hdual price share cap hw hz hvc hwf).2 _ _ diagonal_integral).2
  change fixtureCost (fun _ => 1) diagonal - (fixtureOpt FixtureIntegral).toReal ≤
    fixtureCost (fun _ => 1) diagonal - ((∑ j, price j) - ∑ i, cap i) at hg
  rw [diagonal_cost, fixture_dual_value] at hg
  linarith only [hg]

end Domains.OperationsResearch.FacilityLocation
