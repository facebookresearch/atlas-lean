/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Consumer.ExpenditureMonotonicity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Regression checks for expenditure over the nonnegative orthant -/

open Set
open MathlibExt.Economics.ExpenditureFunction

local notation "X" => Ici (0 : Fin 1 → ℝ)

private abbrev bundle (t : ℝ) : Fin 1 → ℝ := fun _ => t
private abbrev linearUtility (x : Fin 1 → ℝ) : ℝ := x 0
private abbrev shiftedSquare (x : Fin 1 → ℝ) : ℝ := (x 0 - 1) ^ 2

private theorem oneGoodCostMin (p t : ℝ) (hp : 0 ≤ p) :
    ∀ y ∈ X, t ≤ linearUtility y → bundle p ⬝ᵥ bundle t ≤ bundle p ⬝ᵥ y := by
  intro y _ hy
  simpa only [dotProduct, Fin.sum_univ_one] using mul_le_mul_of_nonneg_left hy hp

private theorem oneGoodExpenditure (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    expenditure linearUtility X (bundle p) t = p * t := by
  calc
    expenditure linearUtility X (bundle p) t = bundle p ⬝ᵥ bundle t :=
      expenditure_eq_of_minimizer (fun _ => ht) le_rfl (oneGoodCostMin p t hp)
    _ = p * t := by simp [dotProduct]

-- The bundle 1 reaches the target, costs no more than any feasible bundle, and attains expenditure.
example : bundle 1 ∈ X ∧ 1 ≤ linearUtility (bundle 1) ∧
    (∀ y ∈ X, 1 ≤ linearUtility y → bundle 2 ⬝ᵥ bundle 1 ≤ bundle 2 ⬝ᵥ y) ∧
    expenditure linearUtility X (bundle 2) 1 = bundle 2 ⬝ᵥ bundle 1 := by
  refine ⟨fun _ => zero_le_one, le_rfl, oneGoodCostMin 2 1 (by norm_num), ?_⟩
  rw [oneGoodExpenditure 2 1 (by norm_num) zero_le_one]
  simp [dotProduct]

-- The cost rises from 2 to 3 when the price rises from 2 to 3 at the same target.
example : expenditure linearUtility X (bundle 2) 1 ≤ expenditure linearUtility X (bundle 3) 1 := by
  rw [oneGoodExpenditure 2 1 (by norm_num) zero_le_one,
    oneGoodExpenditure 3 1 (by norm_num) zero_le_one]
  norm_num

-- Strictness starts at the boundary target `linearUtility 0 = 0`.
example : expenditure linearUtility X (bundle 2) 0 < expenditure linearUtility X (bundle 2) 1 := by
  rw [oneGoodExpenditure 2 0 (by norm_num) le_rfl,
    oneGoodExpenditure 2 1 (by norm_num) zero_le_one]
  norm_num

private theorem oneGoodZeroCost {u : (Fin 1 → ℝ) → ℝ} {v : ℝ} (hv : v ≤ u 0) :
    expenditure u X (bundle 2) v = 0 := by
  calc
    expenditure u X (bundle 2) v = bundle 2 ⬝ᵥ (0 : Fin 1 → ℝ) := by
      apply expenditure_eq_of_minimizer (mem_Ici.mpr le_rfl) hv
      intro y hy _
      rw [dotProduct_zero]
      exact dotProduct_nonneg_of_nonneg (fun _ => by norm_num) hy
    _ = 0 := dotProduct_zero _

-- Both 0 and 1 are attained; the zero bundle reaches 1, not the lower target exactly.
-- Thus expenditure is constant (and hence nondecreasing) between these two targets.
example : (0 : ℝ) ∈ shiftedSquare '' X ∧ (1 : ℝ) ∈ shiftedSquare '' X ∧
    expenditure shiftedSquare X (bundle 2) 0 = 0 ∧
    expenditure shiftedSquare X (bundle 2) 1 = 0 := by
  refine ⟨⟨bundle 1, fun _ => zero_le_one, by norm_num [shiftedSquare]⟩,
    ⟨0, mem_Ici.mpr le_rfl, by norm_num [shiftedSquare]⟩,
    oneGoodZeroCost (by norm_num [shiftedSquare]), oneGoodZeroCost (by norm_num [shiftedSquare])⟩

-- For constant utility 7, the only attained target is 7, with zero expenditure.
example : (fun _ : Fin 1 → ℝ => (7 : ℝ)) '' X = {7} ∧
    expenditure (fun _ => 7) X (bundle 2) 7 = 0 := by
  refine ⟨?_, oneGoodZeroCost le_rfl⟩
  ext v
  constructor
  · rintro ⟨_, _, rfl⟩
    exact mem_singleton 7
  · rintro rfl
    exact ⟨0, mem_Ici.mpr le_rfl, rfl⟩

-- A client obtains a minimizing bundle and compares its cost with another feasible bundle.
example : ∃ x ∈ X, 1 ≤ linearUtility x ∧
    expenditure linearUtility X (bundle 2) 1 = bundle 2 ⬝ᵥ x ∧
    bundle 2 ⬝ᵥ x ≤ bundle 2 ⬝ᵥ bundle 2 := by
  have hcont : ContinuousOn linearUtility X := (continuous_apply 0).continuousOn
  obtain ⟨hatt, _⟩ := expenditure_monotonicity hcont
  obtain ⟨x, hx, hxu, hmin, he⟩ := hatt (bundle 2) (fun _ => by norm_num) 1
    ⟨bundle 1, fun _ => zero_le_one, rfl⟩
  exact ⟨x, hx, hxu, he, hmin (bundle 2) (fun _ => by norm_num) (by norm_num)⟩

-- A client gets strict growth at positive prices just from continuity and attained levels.
example : expenditure linearUtility X (bundle 2) 1 < expenditure linearUtility X (bundle 2) 2 := by
  have hcont : ContinuousOn linearUtility X := (continuous_apply 0).continuousOn
  obtain ⟨_, _, _, hstrict, _⟩ := expenditure_monotonicity hcont
  exact hstrict (bundle 2) (fun _ => by norm_num)
    ⟨⟨bundle 1, fun _ => zero_le_one, rfl⟩, by norm_num⟩
    ⟨⟨bundle 2, fun _ => by norm_num, rfl⟩, by norm_num⟩ (by norm_num)
