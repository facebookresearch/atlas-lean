/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.DividedDifferenceRecurrence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset Lagrange

private lemma singleton_injective (x : Fin 1 → ℝ) : Function.Injective x := by
  intro i j _
  exact Subsingleton.elim i j

example (x : Fin 1 → ℝ) (f : ℝ → ℝ) :
    dividedDifferenceTable x (singleton_injective x) f 0 0 (by decide) = f (x 0) :=
  dividedDifferenceTable_zero x (singleton_injective x) f 0 (by decide)

private noncomputable def nodes (i : Fin 3) : ℝ :=
  if i.val = 0 then 3 else if i.val = 1 then 0 else 2

private lemma nodes_injective : Function.Injective nodes := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [nodes] at h

-- The first pair is descending, so the spacing used here is negative.
example : dividedDifferenceTable nodes nodes_injective (fun t ↦ t ^ 2) 0 1 (by decide) = 3 := by
  rw [dividedDifferenceTable_succ nodes nodes_injective _ 0 0 (by decide)]
  simp only [dividedDifferenceTable_zero nodes nodes_injective _ 0 (by decide),
    dividedDifferenceTable_zero nodes nodes_injective _ 1 (by decide)]
  norm_num [nodes]

-- The second divided difference of a monic quadratic is one, also at nonmonotone nodes.
example : dividedDifferenceTable nodes nodes_injective (fun t ↦ t ^ 2) 0 2 (by decide) = 1 := by
  rw [dividedDifferenceTable_succ nodes nodes_injective _ 0 1 (by decide),
    dividedDifferenceTable_succ nodes nodes_injective _ 1 0 (by decide),
    dividedDifferenceTable_succ nodes nodes_injective _ 0 0 (by decide)]
  simp only [dividedDifferenceTable_zero nodes nodes_injective _ 0 (by decide),
    dividedDifferenceTable_zero nodes nodes_injective _ 1 (by decide),
    dividedDifferenceTable_zero nodes nodes_injective _ 2 (by decide)]
  norm_num [nodes]

-- Constant samples cancel in both positive-order rows.
example : dividedDifferenceTable nodes nodes_injective (fun _ ↦ 7) 0 2 (by decide) = 0 := by
  rw [dividedDifferenceTable_succ nodes nodes_injective _ 0 1 (by decide),
    dividedDifferenceTable_succ nodes nodes_injective _ 1 0 (by decide),
    dividedDifferenceTable_succ nodes nodes_injective _ 0 0 (by decide)]
  simp [dividedDifferenceTable_zero nodes nodes_injective _ 0 (by decide),
    dividedDifferenceTable_zero nodes nodes_injective _ 1 (by decide),
    dividedDifferenceTable_zero nodes nodes_injective _ 2 (by decide)]

example : (∑ k ∈ range 2, (range (2 - k)).card) = 3 := by
  rw [dividedDifferenceTable_update_count 2]
