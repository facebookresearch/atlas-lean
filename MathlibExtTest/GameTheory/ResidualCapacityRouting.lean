/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ResidualCapacityRouting
import Mathlib.Tactic

/-! # Two parallel paths with unequal capacities

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (reciprocal delay family). The capacities, equilibrium, strictly cheaper split, and finite and infinite cost checks, including zero demand, are proved here. -/

open MathlibExt.GameTheory.SelfishRouting RoutingInstance ResidualCapacity Finset
open scoped ENNReal

private def cap : Fin 2 → ℝ := ![3, 1]
private noncomputable def roads : RoutingInstance (Fin 2) Unit (Fin 2) where
  edges p := {p}
  commodity _ := ()
  latency e x := 1 / (cap e - x)

private lemma amount (f : Fin 2 → ℝ) (e : Fin 2) : roads.edgeFlow f e = f e := by
  simp [edgeFlow, roads, Finset.sum_filter]

private lemma admitted (f : Fin 2 → ℝ) : roads.IsFeasible (fun _ => 2) f ↔
    (0 ≤ f 0 ∧ 0 ≤ f 1) ∧ f 0 + f 1 = 2 := by
  simp [IsFeasible, roads, Fin.sum_univ_two, Fin.forall_fin_two]

private noncomputable def split (f : Fin 2 → ℝ) := total roads cap (fun _ => 2) f

private lemma finite_split {f : Fin 2 → ℝ} (hf : roads.IsFeasible (fun _ => 2) f)
    (h₀ : f 0 < 3) (h₁ : f 1 < 1) : split f = ENNReal.ofReal
      (f 0 / (3 - f 0) + f 1 / (1 - f 1)) := by
  rw [split, total, ite_eq_left hf, Fin.sum_univ_two, amount, amount]
  change ENNReal.ofReal (f 0) * ResidualCapacity.latency 3 (f 0) +
    ENNReal.ofReal (f 1) * ResidualCapacity.latency 1 (f 1) = _
  rw [ResidualCapacity.latency, ite_eq_left h₀, ResidualCapacity.latency, ite_eq_left h₁]
  rw [← ENNReal.ofReal_mul (hf.1 0), ← ENNReal.ofReal_mul (hf.1 1), ← ENNReal.ofReal_add]
  · congr 1; ring
  · positivity [hf.1 0, h₀]
  · positivity [hf.1 1, h₁]

private noncomputable def eqFlow : Fin 2 → ℝ := ![2, 0]
private noncomputable def cheaper : Fin 2 → ℝ := ![7 / 4, 1 / 4]

private lemma feas_eq : roads.IsFeasible (fun _ => 2) eqFlow := by rw [admitted]; norm_num [eqFlow]
private lemma feas_ch : roads.IsFeasible (fun _ => 2) cheaper := by
  rw [admitted]; norm_num [cheaper]

private lemma wardrop : roads.IsWardrop eqFlow := by
  intro p q _ _
  have h (a : Fin 2) : roads.pathLatency eqFlow a = 1 := by
    rw [pathLatency]; change ∑ e ∈ ({a} : Finset (Fin 2)), 1 / (cap e - roads.edgeFlow eqFlow e) = 1
    simp only [sum_singleton, amount]; fin_cases a <;> norm_num [cap, eqFlow]
  simp [h]

-- Both paths have latency one at equilibrium. Moving a quarter unit to the smaller edge
-- reduces total cost from 2 to 26/15: the comparison is not just equality of two costs.
example : roads.IsWardrop eqFlow ∧ split cheaper < split eqFlow ∧
    split eqFlow ≤ ENNReal.ofReal ((1 + 1 / Real.sqrt (1 / 3)) / 2) * split cheaper := by
  have h := (wardrop_comparison roads cap (by intro e; fin_cases e <;> norm_num [cap])
    (by intros; rfl) (fun _ => 2) eqFlow feas_eq wardrop (1 / 3) (by norm_num) (by norm_num)
    (by intro e; rw [amount]; fin_cases e <;> norm_num [eqFlow, cap])).2 cheaper
  refine ⟨wardrop, ?_, h⟩
  rw [finite_split feas_eq (by norm_num [eqFlow]) (by norm_num [eqFlow]),
    finite_split feas_ch (by norm_num [cheaper]) (by norm_num [cheaper])]
  norm_num [eqFlow, cheaper, ENNReal.ofReal_lt_ofReal_iff]

-- The first split meets demand but saturates edge 1, the next overloads it, and the last
-- two fail, respectively, the demand and nonnegativity constraints. All cost infinity.
example : split ![1, 1] = ⊤ ∧ split ![0, 2] = ⊤ ∧
    split ![0, 0] = ⊤ ∧ split ![5 / 2, -(1 / 2)] = ⊤ := by
  have sat (f : Fin 2 → ℝ) (hf : roads.IsFeasible (fun _ => 2) f) (h : 1 ≤ f 1) : split f = ⊤ := by
    rw [split, total, ite_eq_left hf]; apply ENNReal.sum_eq_top.mpr
    refine ⟨1, mem_univ _, ?_⟩
    rw [amount, ResidualCapacity.latency, ite_eq_right (by simpa [cap] using not_lt.mpr h),
      ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine ⟨sat _ (by rw [admitted]; norm_num) (by norm_num),
    sat _ (by rw [admitted]; norm_num) (by norm_num), ?_⟩
  norm_num [split, total, admitted]

-- The endpoint β = 1 allows zero demand. The optimal-cost comparison still makes sense,
-- whereas a ratio would require dividing zero by zero.
example : total roads cap (fun _ => 0) (fun _ => 0) = 0 ∧
    total roads cap (fun _ => 0) (fun _ => 0) ≤ ⨅ g, total roads cap (fun _ => 0) g := by
  have feasible : roads.IsFeasible (fun _ => 0) (fun _ => 0) := by simp [IsFeasible]
  have eqm : roads.IsWardrop (fun _ => 0) := by simp [IsWardrop]
  have h := wardrop_le_optimum roads cap (by intro e; fin_cases e <;> norm_num [cap])
    (by intros; rfl) _ _ feasible eqm 1 (by norm_num) (by norm_num) (by simp [amount])
  exact ⟨by simp [total, feasible, amount], by simpa using h⟩
