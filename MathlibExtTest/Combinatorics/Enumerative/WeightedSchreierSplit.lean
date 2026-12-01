/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSplit

/-! # Tests for the weighted Schreier split and diagonal -/

open MetaMathlibExt

-- The only admissible set omitting 2 is the empty set; it can occur with or without 2.
example : weightedSchreierCount 2 2 = 2 := by
  rw [weightedSchreierCount_eq_card_omit_add_card_insert (by decide) le_rfl]
  decide +kernel

-- The admissible sets omitting 5 are ∅, {2}, {3}, {4}, and {3, 4}; all allow 5 to be inserted.
example : weightedSchreierCount 5 5 = 10 := by
  rw [weightedSchreierCount_eq_card_omit_add_card_insert (by decide) le_rfl]
  decide +kernel

example {n : ℕ} (hn : 1 ≤ n) : weightedSchreierCount n n = Nat.fib n + Nat.fib n := by
  rw [weightedSchreierCount_diag hn, two_mul]
