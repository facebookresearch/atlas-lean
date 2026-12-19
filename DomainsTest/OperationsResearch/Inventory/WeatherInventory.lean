/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.Inventory.WeatherInventory
import Mathlib.Tactic

open Inventory.WeatherInventory

-- State-dependent revenues are sales minus the cost of the whole order, not unsold stock
-- refunded at cost. Ordering above the sales cap does not generate extra revenue.
example : profit true 500 0 = 2500 ∧ profit false 500 0 = -1500 ∧
    profit true 100 1000 = -1500 ∧ profit false 100 1000 = 3500 ∧
    profit false 0 1001 = 2998 := by decide

private abbrev menu := {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500}

-- This non-endpoint order attains the same maximum as both textbook plans only at the cutoff.
example : IsMaxOn (expected (5 / 9)) menu (322, 445) ∧
    ¬ IsMaxOn (expected (1 / 2)) menu (322, 445) ∧
    ¬ IsMaxOn (expected (3 / 5)) menu (322, 445) := by
  have h (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) := optimal_orders hp 322 445 (by decide)
  refine ⟨(h _ (by constructor <;> norm_num)).mpr ?_, ?_, ?_⟩
  · norm_num; exact ⟨111, by decide, by decide, by decide⟩
  · intro opt; have bad := (h _ (by constructor <;> norm_num)).mp opt; norm_num at bad
  · intro opt; have bad := (h _ (by constructor <;> norm_num)).mp opt; norm_num at bad

-- Allowing unused cash does not insert another optimal order at the indifference boundary.
example : expected (5 / 9) (100, 1000) = 6500 / 9 ∧
    expected (5 / 9) (500, 0) = 6500 / 9 ∧ expected (5 / 9) (100, 999) < 6500 / 9 := by
  norm_num [expected, profit]

-- Buying for rain only half of the time under fair weather loses 250 relative to always
-- buying for sunshine. Rain probability and the probability of the buyer's plan are distinct.
example : (1 / 2 : ℝ) * expected (1 / 2) (500, 0) + (1 / 2 : ℝ) * expected (1 / 2) (100, 1000) =
    750 := by norm_num [expected, profit]
