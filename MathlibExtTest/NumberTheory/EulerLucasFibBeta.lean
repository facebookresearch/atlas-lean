/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerLucasBinomialSum
import Mathlib.Tactic.LinearCombination

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open Finset MetaMathlibExt

-- The two inner convolutions contribute `-√5` and `1`, respectively.
example : (∑ n ∈ range (1 + 1), ∑ k ∈ range (n + 1),
    (-1 : ℝ) ^ (1 - n) * (Real.sqrt 5 / 2) ^ (k + 1 - n) *
      (Nat.choose n k : ℝ) * (Nat.choose 1 n : ℝ) *
      (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ)) = 1 - Real.sqrt 5 := by
  have h₀ : (eulerSecNumber 0 : ℝ) * (lucasNumber 0 : ℝ) = 2 := by
    simpa [sum_range_succ] using sum_choose_eulerSec_lucas 0
  have h₁ : (eulerSecNumber 0 : ℝ) * (lucasNumber 1 : ℝ) +
      Real.sqrt 5 / 2 * (eulerSecNumber 1 : ℝ) * (lucasNumber 0 : ℝ) = 1 := by
    simpa [sum_range_succ] using sum_choose_eulerSec_lucas 1
  norm_num [sum_range_succ]
  linear_combination -(Real.sqrt 5 / 2) * h₀ + h₁

example : 2 * fibBeta ^ 1 = 1 - Real.sqrt 5 := by
  rw [fibBeta_eq_goldenConj, Real.goldenConj]
  ring

-- The public identity at its first signed degree.
example : (∑ n ∈ range (1 + 1), ∑ k ∈ range (n + 1),
    (-1 : ℝ) ^ (1 - n) * (Real.sqrt 5 / 2) ^ (k + 1 - n) *
      (Nat.choose n k : ℝ) * (Nat.choose 1 n : ℝ) *
      (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ)) = 2 * fibBeta ^ 1 :=
  sum_eulerSec_lucas_eq_two_fibBeta_pow 1

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
