/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.PrimeInterval.Nagura

namespace MathlibExtTest.NumberTheory.PrimeInterval.Nagura

open MathlibExt.NumberTheory.NaguraPrimeGapWanted

-- At the lower endpoint, 29 is strictly between 25 and 30.
example : Nat.Prime 29 ∧ (25 : ℝ) < 29 ∧ (29 : ℝ) < 6 * 25 / 5 := by
  norm_num

-- At the prime endpoint 31, use 37 rather than 31.
example : Nat.Prime 37 ∧ (31 : ℝ) < 37 ∧ (37 : ℝ) < 6 * 31 / 5 := by
  norm_num

-- At the threshold for Breusch's bound, 53 works even in the narrower interval.
example : Nat.Prime 53 ∧ (48 : ℝ) < 53 ∧ (53 : ℝ) < (9 / 8 : ℝ) * 48 ∧
    (53 : ℝ) < 6 * 48 / 5 := by
  norm_num

-- The public theorem also applies at nonintegral inputs.
example : ∃ p : ℕ, Nat.Prime p ∧ (101 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) < 6 * (101 / 2) / 5 :=
  nagura_prime_gap (101 / 2) (by norm_num)

end MathlibExtTest.NumberTheory.PrimeInterval.Nagura
