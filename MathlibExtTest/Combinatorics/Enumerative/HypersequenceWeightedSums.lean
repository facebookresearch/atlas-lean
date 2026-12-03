/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSmallCases
import MathlibExt.Combinatorics.Enumerative.HypersequenceBinomial
import MathlibExt.Combinatorics.Enumerative.HypersequenceWeightedSums

open Finset MetaMathlibExt

-- At degree zero the lower-degree sum is empty, even when the index starts at zero.
example (a : ℕ → ℂ) (r n : ℕ) :
    ∑ k ∈ range (n + 1), hypersequence a r k = hypersequence a (r + 1) n := by
  simpa using sum_pow_mul_hypersequence_recurrence a 0 r n

-- A quadratic weight at positive generation involves both lower-degree sums.
example :
    ∑ k ∈ range 3, (k : ℂ) ^ 2 * hypersequence (fun _ => (1 : ℂ)) 1 k = 14 := by
  rw [sum_pow_mul_hypersequence_recurrence (fun _ => 1) 2 1 2]
  simp_rw [fun k => (hypersequence_eq_sum_choose (fun _ => (1 : ℂ)) (r := 2) (by decide) k).1]
  norm_num [sum_range_succ, Nat.choose]

private def ones : ℕ → ℂ := fun _ => 1

-- At cutoff 2 the first-generation terms are 1, 2, 3. The second and third
-- generations have values 6 and 10 at 2, so both coefficient expressions give 3 * 6 - 10.
example : ∑ k ∈ range 3, (k : ℂ) ^ 1 * hypersequence ones 1 k = 8 := by
  simp_rw [fun k => (hypersequence_eq_sum_choose ones (r := 1) (by decide) k).1]
  norm_num [ones, sum_range_succ, Nat.choose]

example : ∑ m ∈ range 2, alternatingBinomialPowerSum 1 m 1 (2 + 1) *
    hypersequence ones (1 + m + 1) 2 = 8 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(alternatingBinomialPowerSum_small_cases 1 (2 + 1) 1 0).1,
    (alternatingBinomialPowerSum_small_cases 1 (2 + 1) 1 0).2.1]
  rw [(hypersequence_eq_sum_choose ones (r := 2) (by decide) 2).1,
    (hypersequence_eq_sum_choose ones (r := 3) (by decide) 2).1]
  norm_num [ones, sum_range_succ, Nat.choose]

example : ∑ j ∈ range 2, (Nat.choose 1 j : ℂ) *
    (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
      hypersequence ones (1 + m + 1) 2) * ((2 : ℂ) + 1) ^ (1 - j) = 8 := by
  norm_num [sum_range_succ, Nat.choose, Nat.stirlingSecond]
  rw [(hypersequence_eq_sum_choose ones (r := 2) (by decide) 2).1,
    (hypersequence_eq_sum_choose ones (r := 3) (by decide) 2).1]
  norm_num [ones, sum_range_succ, Nat.choose]

example :
    (∑ k ∈ range 3, (k : ℂ) ^ 1 * hypersequence ones 1 k) =
        ∑ m ∈ range 2, alternatingBinomialPowerSum 1 m 1 (2 + 1) *
          hypersequence ones (1 + m + 1) 2 ∧
      (∑ k ∈ range 3, (k : ℂ) ^ 1 * hypersequence ones 1 k) =
        ∑ j ∈ range 2, (Nat.choose 1 j : ℂ) *
          (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
            hypersequence ones (1 + m + 1) 2) * ((2 : ℂ) + 1) ^ (1 - j) :=
  sum_pow_mul_hypersequence_eq ones 1 2 1
