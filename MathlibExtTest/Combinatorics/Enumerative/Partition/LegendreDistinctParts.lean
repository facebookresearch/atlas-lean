/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.LegendreDistinctParts

/-! Regression tests for Legendre's identity for partitions into distinct parts. -/

namespace MetaMathlibExt

-- Clients: `2 * 5 = 2 * (3 * 2 - 1)` and `n = 3` is not generalized pentagonal.
example : ∑ p ∈ Nat.Partition.distincts 5, (-1 : ℤ) ^ p.parts.card = (-1) ^ 2 :=
  (sum_distincts_neg_one_pow_card 5).1 2 (Or.inr (by decide))

example : ∑ p ∈ Nat.Partition.distincts 3, (-1 : ℤ) ^ p.parts.card = 0 :=
  (sum_distincts_neg_one_pow_card 3).2 fun j => by
    constructor <;> intro h <;>
    · have hj : j ≤ 3 := by
        by_contra hlt
        have h4 : 4 ≤ j := by omega
        have h5 : 11 ≤ 3 * j - 1 := by omega
        nlinarith
      interval_cases j <;> omega

end MetaMathlibExt
