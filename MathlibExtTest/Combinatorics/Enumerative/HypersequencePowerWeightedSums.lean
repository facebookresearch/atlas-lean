/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSmallCases
import MathlibExt.Combinatorics.Enumerative.HypersequenceWeightedSums

namespace MathlibExtTest.Combinatorics.Enumerative.HypersequencePowerWeightedSums

open Finset MetaMathlibExt

private def a (k : ℕ) : ℂ := (k : ℂ) + 1

-- Compute the three expressions separately: the input sum is 0 + 2 + 6,
-- and each hypersequence formula is 3 * 6 - 10.
example : (∑ k ∈ range 3, (k : ℂ) ^ 1 * a k) = 8 ∧
    (∑ m ∈ range 2, alternatingBinomialPowerSum 1 m 1 3 * hypersequence a (m + 1) 2) = 8 ∧
    (∑ j ∈ range 2, ((1 : ℕ).choose j : ℂ) *
      (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
        hypersequence a (m + 1) 2) * (3 : ℂ) ^ (1 - j)) = 8 := by
  have hfirst (n : ℕ) : hypersequence a 1 n = ∑ k ∈ range (n + 1), a k := by
    rw [show (1 : ℕ) = 0 + 1 by decide, hypersequence_succ]
    simpa only [one_mul] using sum_mul_hypersequence_zero a (fun _ => 1) n
  have h₁ : hypersequence a 1 2 = 6 := by
    rw [hfirst]
    norm_num [a, sum_range_succ]
  have h₂ : hypersequence a 2 2 = 10 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, hypersequence_succ]
    norm_num [hfirst, a, sum_range_succ]
  have hp := alternatingBinomialPowerSum_small_cases 1 3 1 0
  refine ⟨?_, ?_, ?_⟩
  · norm_num [a, sum_range_succ]
  · norm_num [sum_range_succ, hp.1, hp.2.1, h₁, h₂]
  · norm_num [sum_range_succ, Nat.stirlingSecond, Nat.choose, h₁, h₂]

-- Use Corollary 3 as a client at the lower boundary of both indices.
example (b : ℕ → ℂ) : b 0 = alternatingBinomialPowerSum 0 0 1 1 * hypersequence b 1 0 := by
  simpa only [sum_range_one, pow_zero, one_mul, Nat.cast_zero, zero_add] using
    (sum_pow_mul_eq b 0 0).1

end MathlibExtTest.Combinatorics.Enumerative.HypersequencePowerWeightedSums
