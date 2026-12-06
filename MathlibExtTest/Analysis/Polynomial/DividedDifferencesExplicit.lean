/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.DividedDifferencesExplicit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for explicit divided differences on uneven nodes -/

noncomputable section

namespace Lagrange.DividedDifferencesTests

open Finset

private def nodes (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 else 3

private theorem nodes_injective : Function.Injective nodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [nodes] at h <;> rfl

private def spike (t : ℝ) : ℝ := if t = 1 then 3 else 0

private theorem spike_at_other_node {i : Fin 3} (hi : i ≠ 1) : spike (nodes i) = 0 := by
  have h : nodes i ≠ nodes 1 := fun heq ↦ hi (nodes_injective heq)
  have h1 : nodes 1 = 1 := by norm_num [nodes]
  rw [h1] at h
  simp [spike, h]

-- Only the middle term contributes; its two denominator factors have opposite signs.
private theorem final_spike :
    (dividedDifferences nodes nodes_injective spike).val 2 = -(3 / 2) := by
  change (dividedDifferences nodes nodes_injective spike).val (Fin.last 2) = _
  rw [dividedDifferences_last_eq_sum, sum_eq_single (1 : Fin 3)]
  · have h : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [h]
    norm_num [nodes, spike, prod_insert]
  · intro i _ hi
    rw [spike_at_other_node hi, zero_div]
  · simp

-- The prefix with just the first two nodes must not use the third in its denominator.
example : (dividedDifferences nodes nodes_injective spike).val 1 = 3 := by
  have hs : Iic (1 : Fin 3) = {0, 1} := by decide
  rw [dividedDifferences_eq_sum_Iic, hs, sum_eq_single (1 : Fin 3)]
  · have h : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
    rw [h]
    norm_num [nodes, spike]
  · intro i _ hi
    rw [spike_at_other_node hi, zero_div]
  · simp

-- A constant sample has degree below the prefix bound; the two weighted terms cancel.
example : (dividedDifferences nodes nodes_injective (fun _ ↦ 1)).val 1 = 0 := by
  have hs : Iic (1 : Fin 3) = {0, 1} := by decide
  have h0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have h1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have hn : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  rw [dividedDifferences_eq_sum_Iic, hs, sum_insert hn]
  norm_num [h0, h1, nodes]

-- Swapping the first and last nodes preserves the nonzero second difference.
example :
    (dividedDifferences (nodes ∘ Equiv.swap 0 2)
      (nodes_injective.comp (Equiv.swap (0 : Fin 3) 2).injective) spike).val 2 = -(3 / 2) := by
  change (dividedDifferences (nodes ∘ Equiv.swap 0 2)
    (nodes_injective.comp (Equiv.swap (0 : Fin 3) 2).injective) spike).val (Fin.last 2) = _
  rw [dividedDifferences_last_comp_perm]
  exact final_spike

end Lagrange.DividedDifferencesTests
