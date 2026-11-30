/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.FareyRankTwoDivPeriod

open Finset MathlibExt.NumberTheory.FareyNumeratorWanted

-- With c = 2 only numerator 1 contributes: the denominators grow from {2, 3} to {3, 4, 5}.
example : fareyRank 3 (2 / 3) = 2 ∧ fareyRank 5 (2 / 5) = 3 := by
  change fareyRank (2 * 3 / 2) (2 / (3 : ℕ)) = 2 ∧
    fareyRank (2 * 5 / 2) (2 / (5 : ℕ)) = 3
  rw [fareyRank_two_div_eq_sum_card_coprime 2 3 (by decide),
    fareyRank_two_div_eq_sum_card_coprime 2 5 (by decide)]
  decide

-- With c = 4 the three nonempty numerator classes contribute 5 + 1 + 1 and 23 + 7 + 5.
-- The cutoff fraction itself (for example 2/3 at order 6) is excluded.
example : (fareyRank 30 (2 / 15) : ℚ) - fareyRank 6 (2 / 3) = 28 ∧
    (12 : ℚ) / 2 * ((4 : ℚ) * (∑ j ∈ Icc 1 4, (Nat.totient j : ℚ) / j) -
      (∑ j ∈ Icc 1 4, (Nat.totient j : ℚ))) = 28 := by
  change (fareyRank (4 * 15 / 2) (2 / (15 : ℕ)) : ℚ) - fareyRank (4 * 3 / 2) (2 / (3 : ℕ)) = 28 ∧ _
  rw [fareyRank_two_div_eq_sum_card_coprime 4 15 (by decide),
    fareyRank_two_div_eq_sum_card_coprime 4 3 (by decide)]
  decide +kernel

-- Client of the period theorem: lcm(1, 2) = 2 and both totients are 1.
example : (fareyRank 5 (2 / 5) : ℚ) = fareyRank 3 (2 / 3) + 1 := by
  have h := fareyRank_two_div_add_lcm 2 3 1 ⟨1, rfl⟩ (by decide) ⟨1, rfl⟩
    (by decide) (by decide)
  have hL : (Icc 1 2 : Finset ℕ).lcm id = 2 := by decide
  have hA : ((2 : ℕ) : ℚ) * (∑ j ∈ Icc 1 2, (Nat.totient j : ℚ) / j) -
      (∑ j ∈ Icc 1 2, (Nat.totient j : ℚ)) = 1 := by decide +kernel
  dsimp only at h
  rw [hL, hA] at h
  norm_num at h
  exact h
