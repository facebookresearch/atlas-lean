/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumCentralBinomMulOddHarmonicDivChooseMulCentralBinomMulSq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the shifted odd-harmonic central binomial series

The shift one evaluation exercises the nonempty correction sum. Independent finite
calculations check the first three summands and the correction's sign.
-/

namespace MathlibExtTest.Analysis
namespace NorlundSeriesTsumCentralBinomMulOddHarmonicDivChooseMulCentralBinomMulSq

example :
    ∑ n ∈ Finset.range 3, (n.centralBinom : ℝ) *
      (∑ j ∈ Finset.range n, 1 / (2 * (j : ℝ) + 1)) /
      (((n + 1).choose 1 : ℝ) * ((n + 2).centralBinom : ℝ) * ((n : ℝ) + 2) ^ 2) =
        1 / 126 := by
  norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]

example :
    ∑ n ∈ Finset.range 1, (-1 : ℝ) ^ (1 - n) * ((1 : ℕ).choose n : ℝ) /
      (((1 - n).centralBinom : ℝ) * ((n + 1).centralBinom : ℝ)) *
      (∑ j ∈ Finset.range (1 - n), 1 / (2 * (j : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2 =
        -1 / 4 := by
  norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]

example :
    ∑' n : ℕ, (n.centralBinom : ℝ) *
      (∑ j ∈ Finset.range n, 1 / (2 * (j : ℝ) + 1)) /
      (((n : ℝ) + 1) * ((n + 2).centralBinom : ℝ) * ((n : ℝ) + 2) ^ 2) =
        Real.pi ^ 2 / 144 - 2 * Real.log 2 / 9 + 7 / 72 := by
  have h := MetaMathlibExt.tsum_centralBinom_mul_odd_harmonic_div_choose_mul_centralBinom_mul_sq 1
  have hc₁ : (1 : ℕ).centralBinom = 2 := by decide
  have hc₂ : (2 : ℕ).centralBinom = 6 := by decide
  norm_num [Finset.sum_range_succ, harmonic, hc₁, hc₂, Nat.choose_one_right] at h
  calc
    _ = -((1 - Real.pi ^ 2 / 6) / 24) +
        (-(2 * Real.log 2) + -1) / 12 * (4 / 3) + 1 / 4 := by
      simpa only [one_div, add_assoc, one_add_one_eq_two] using h
    _ = _ := by ring

end NorlundSeriesTsumCentralBinomMulOddHarmonicDivChooseMulCentralBinomMulSq
end MathlibExtTest.Analysis
