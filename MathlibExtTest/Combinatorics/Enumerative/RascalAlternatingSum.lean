/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RascalAlternatingSum
import Mathlib.Tactic.NormNum

open Finset MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

-- Compute the signed sum of row six independently from the binomial formula.
example : (∑ k ∈ range 7, (-1 : ℤ) ^ k * (rascalGen 1 k 6 : ℤ)) = -2 := by
  calc
    _ = ∑ k ∈ range 7, (-1 : ℤ) ^ k *
        (∑ i ∈ range 2, (k.choose i : ℤ) * ((6 - k).choose i : ℤ)) := by
      apply sum_congr rfl
      intro k hk
      rw [rascalGen_eq_sum 1 6 k (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := by norm_num [sum_range_succ, Nat.choose]

-- At ascent bound three on row four the binomial coefficient vanishes.
example : (∑ k ∈ range (2 * 2 + 1), (-1 : ℤ) ^ k * (rascalGen 3 k (2 * 2) : ℤ)) = 0 := by
  rw [sum_rascalGen_alternating_even 3 2]
  norm_num [Nat.choose]

-- The same value follows using the new alternating-sum theorem.
example : (∑ k ∈ range (2 * 3 + 1), (-1 : ℤ) ^ k * (rascalGen 1 k (2 * 3) : ℤ)) = -2 := by
  rw [sum_rascalGen_alternating_even 1 3]
  norm_num [Nat.choose]

-- The empty word contributes one, even for an odd ascent bound.
example : (∑ k ∈ range (2 * 0 + 1), (-1 : ℤ) ^ k * (rascalGen 1 k (2 * 0) : ℤ)) = 1 := by
  rw [sum_rascalGen_alternating_even 1 0]
  norm_num
