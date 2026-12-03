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

-- At (k, ℓ) = (2, 2) the last binomial sum contributes 1, so the count is 7, not 6.
example : weightedSchreierCount 2 4 = 7 := by decide +kernel

example : weightedSchreierCount 3 7 = 28 := by decide +kernel

-- Keep the public theorem usable along the whole row, including its diagonal case.
example (l : ℕ) : weightedSchreierCount 2 (2 + l) =
    2 * ∑ i ∈ Finset.range 1, l.choose i * Nat.fib (2 - i) + 2 * l.choose 1 +
      ∑ j ∈ Finset.Icc 1 l, j.choose (l - j + 2) :=
  weightedSchreierCount_add (k := 2) (hk := le_rfl) (l := l)
