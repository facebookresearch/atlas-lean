/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ThermalBalances.HeatCascade
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Chemistry.HeatIntegration

private def mixed : HeatCascade 3 where
  width := ![3, 5, 2]
  hotCapacityFlow := ![0, 2, 1]
  coldCapacityFlow := ![1, 1, 3]
  width_pos i := by fin_cases i <;> norm_num
  hotCapacityFlow_nonneg i := by fin_cases i <;> norm_num
  coldCapacityFlow_nonneg i := by fin_cases i <;> norm_num

-- Directly compute the four residuals, including both endpoint boundaries.
private theorem mixed_residual (Q : ℝ) (k : Fin 4) :
    mixed.residual Q k = Q + ![0, -3, 2, -2] k := by
  fin_cases k <;> norm_num [HeatCascade.residual, mixed, Finset.sum_filter, Fin.sum_univ_three]

-- Check feasibility and minimality independently: the first interior boundary forces Q ≥ 3.
example : IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k, 0 ≤ mixed.residual Q k} 3 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro k
    rw [mixed_residual]
    fin_cases k <;> norm_num
  · intro Q hQ
    have h := hQ.2 (1 : Fin 4)
    rw [mixed_residual] at h
    simpa using (neg_le_iff_add_nonneg.mpr h)

private theorem mixed_hot : mixed.minimumHotUtility = 3 := by
  unfold HeatCascade.minimumHotUtility
  apply le_antisymm
  · refine max_le (by norm_num) (Finset.sup'_le _ _ fun k _ => ?_)
    rw [mixed_residual]
    fin_cases k <;> norm_num
  · have h : (3 : ℝ) ≤ -mixed.residual 0 1 := by norm_num [mixed_residual]
    exact h.trans ((Finset.le_sup' (fun k => -mixed.residual 0 k) (Finset.mem_univ 1)).trans
      (le_max_right _ _))

example : mixed.coldUtility = 1 := by
  norm_num [HeatCascade.coldUtility, mixed_hot, mixed_residual, Fin.last]

example (k : Fin 4) : mixed.IsPinch k ↔ k = 1 := by
  fin_cases k <;> norm_num [HeatCascade.IsPinch, mixed_hot, mixed_residual]

private def finalDeficit : HeatCascade 1 where
  width _ := 2
  hotCapacityFlow _ := 0
  coldCapacityFlow _ := 3
  width_pos _ := by norm_num
  hotCapacityFlow_nonneg _ := le_rfl
  coldCapacityFlow_nonneg _ := by norm_num

-- The final boundary is the only one that detects the deficit.
example : finalDeficit.minimumHotUtility = 6 ∧ finalDeficit.coldUtility = 0 ∧
    finalDeficit.IsPinch (Fin.last 1) := by
  have h : finalDeficit.minimumHotUtility = 6 := by
    unfold HeatCascade.minimumHotUtility
    apply le_antisymm
    · refine max_le (by norm_num) (Finset.sup'_le _ _ fun k _ => ?_)
      fin_cases k <;>
        norm_num [HeatCascade.residual, finalDeficit, Finset.sum_filter, Fin.sum_univ_one]
    · have hlast : (6 : ℝ) ≤ -finalDeficit.residual 0 (Fin.last 1) := by
        norm_num [HeatCascade.residual, finalDeficit, Finset.sum_filter, Fin.sum_univ_one, Fin.last]
      exact hlast.trans ((Finset.le_sup' (fun k => -finalDeficit.residual 0 k)
        (Finset.mem_univ (Fin.last 1))).trans (le_max_right _ _))
  refine ⟨h, ?_, ?_⟩ <;>
    simp only [HeatCascade.coldUtility, HeatCascade.IsPinch, h] <;>
    norm_num [HeatCascade.residual, finalDeficit, Finset.sum_filter, Fin.sum_univ_one, Fin.last]

private def emptyCascade : HeatCascade 0 where
  width i := Fin.elim0 i
  hotCapacityFlow i := Fin.elim0 i
  coldCapacityFlow i := Fin.elim0 i
  width_pos i := Fin.elim0 i
  hotCapacityFlow_nonneg i := Fin.elim0 i
  coldCapacityFlow_nonneg i := Fin.elim0 i

example (Q : ℝ) : emptyCascade.residual Q 0 = Q := by
  simp [HeatCascade.residual]

example : emptyCascade.minimumHotUtility = 0 ∧ emptyCascade.coldUtility = 0 ∧
    emptyCascade.IsPinch 0 := by
  simp [HeatCascade.minimumHotUtility, HeatCascade.coldUtility, HeatCascade.IsPinch,
    HeatCascade.residual]

-- A client uses the public leastness theorem to rule out a smaller utility.
example : ¬ (0 ≤ (2 : ℝ) ∧ ∀ k, 0 ≤ mixed.residual 2 k) := by
  intro h
  have hle := mixed.isLeast_feasible_hot_utility.2
    (show (2 : ℝ) ∈ {Q : ℝ | 0 ≤ Q ∧ ∀ k, 0 ≤ mixed.residual Q k} from h)
  norm_num [mixed_hot] at hle
