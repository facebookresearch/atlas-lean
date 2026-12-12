/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HistoryGraphParsimony
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the history-graph parsimony cost framework

Concrete cost functions, the AVG pinning, and module re-pairing counts.
-/

open Domains.Biology.ComputationalBiology.HistoryGraphParsimony

/-- The weighted count `α·s + β·r` with positive weights is a cost function. -/
private def weighted (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : CostFunction where
  cost s r := α * s + β * r
  cost_lt_substitution s r := by push_cast; nlinarith [hα]
  cost_lt_rearrangement s r := by push_cast; nlinarith [hβ]

-- Monotonicity on a concrete weighted cost.
example : (weighted 2 3 (by norm_num) (by norm_num)).cost 1 1 ≤
    (weighted 2 3 (by norm_num) (by norm_num)).cost 4 2 := by
  have := (weighted 2 3 (by norm_num) (by norm_num)).mono (by norm_num : (1:ℕ) ≤ 4)
    (by norm_num : (1:ℕ) ≤ 2)
  simpa using this

-- An AVG pins the cost: coinciding bounds force the value.
example {C : ℝ} (h1 : (weighted 1 1 (by norm_num) (by norm_num)).cost 3 2 ≤ C)
    (h2 : C ≤ (weighted 1 1 (by norm_num) (by norm_num)).cost 3 2) :
    C = (weighted 1 1 (by norm_num) (by norm_num)).cost 3 2 :=
  avg_cost_pinned _ rfl rfl h1 h2

-- Module lower-bound contributions ⌈v/2⌉ − 1 for v = 1,2,3,4,5 are 0,0,1,1,2.
example : (moduleRepair 1, moduleRepair 2, moduleRepair 3, moduleRepair 4, moduleRepair 5)
    = (0, 0, 1, 1, 2) := by decide

-- Modules of sizes 3 and 5 give a lower bound of 1 + 2 = 3 rearrangements.
example : moduleRepairCost {3, 5} = 3 := by decide

-- The contribution is zero at size two and positive at size three.
example : moduleRepair 2 = 0 ∧ moduleRepair 3 ≠ 0 := by decide
