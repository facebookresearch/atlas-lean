/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AbsoluteValueEdgeEnergyDeficit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (pos : ∀ x, 0 < f x) :
    boolTotalInfluence f=boolTotalInfluence (fun x => |f x|) :=
  ((absolute_value_edge_energy_deficit f).2.2 (fun x => (pos x).ne')).mpr (Or.inl pos)

private theorem sum_boolCube_one (g : BoolCube 1 → ℝ) :
    ∑ y, g y = g (fun _ => true) + g (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl

private theorem sum_boolCube_two (g : BoolCube 2 → ℝ) :
    ∑ y, g y = g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply, ← add_assoc]

/-- A one-bit table with values `2` and `-3` loses `25/4 - 1/4 = 6` of influence. -/
example :
    let f : BoolCube 1 → ℝ := fun x => if x 0 then 2 else -3
    boolInfluence f 0 = 25/4 ∧ boolInfluence (fun x => |f x|) 0 = 1/4 ∧
      boolInfluence f 0 - boolInfluence (fun x => |f x|) 0 = 6 := by
  intro f
  have h := (absolute_value_edge_energy_deficit f).1 0
  have hf : boolInfluence f 0 = 25/4 := by
    rw [boolInfluence, expect_eq_sum_div_two_pow, sum_boolCube_one]
    norm_num [f, flipCoord]
  have hd : boolInfluence f 0 - boolInfluence (fun x => |f x|) 0 = 6 := by
    rw [h, expect_eq_sum_div_two_pow, sum_boolCube_one]; norm_num [f, flipCoord]
  exact ⟨hf, by linarith, hd⟩

/-- A two-bit table with `1` at `00`, `-1` at `11` and `0` elsewhere takes both signs, yet
its total influence `1/2` is unchanged by absolute value: no edge joins opposite signs. -/
example :
    let f : BoolCube 2 → ℝ := fun x =>
      if x 0 = false ∧ x 1 = false then 1 else if x 0 = true ∧ x 1 = true then -1 else 0
    boolTotalInfluence f = 1/2 ∧ boolTotalInfluence f = boolTotalInfluence (fun x => |f x|) ∧
      (∃ x, 0 < f x) ∧ (∃ x, f x < 0) := by
  intro f
  have hf : boolTotalInfluence f = 1/2 := by
    simp only [boolTotalInfluence, boolInfluence, Fin.sum_univ_two, expect_eq_sum_div_two_pow,
      sum_boolCube_two]
    norm_num [f, flipCoord, Function.update]
  refine ⟨hf, (absolute_value_edge_energy_deficit f).2.1.mpr ?_, ⟨![false, false], by simp [f]⟩,
    ⟨![true, true], by simp [f]⟩⟩
  intro x i
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext j; fin_cases j <;> rfl⟩
  fin_cases i <;> cases a <;> cases b <;> norm_num [f, flipCoord, Function.update]
