/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TakagiTrollopeFormula

/-! # Tests for Trollope's formula via the Takagi function -/

open Finset MetaMathlibExt

-- At `r = 0` the correction term vanishes, and the formula reads `S₁(2 ^ k) = 2 ^ k k / 2`.
example : ((∑ i ∈ range (2 ^ 3 + 0), (Nat.digits 2 i).sum : ℕ) : ℝ) = 12 := by
  have : (∑ i ∈ range (2 ^ 3 + 0), (Nat.digits 2 i).sum) = 12 := by decide
  rw [this]; norm_num

-- A client can apply the public theorem with a concrete `k` and `r`.
example :
    ((∑ i ∈ range (2 ^ 2 + 1), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      ((2 ^ 2 + 1 : ℕ) : ℝ) * Real.logb 2 ((2 ^ 2 + 1 : ℕ) : ℝ) / 2 +
        2 ^ 2 / 2 *
          (2 * (((1 : ℕ) : ℝ) / 2 ^ 2) - takagiNewdef 1 (((2 : ℕ) : ℤ) - 1) -
            (1 + ((1 : ℕ) : ℝ) / 2 ^ 2) * Real.logb 2 (1 + ((1 : ℕ) : ℝ) / 2 ^ 2)) :=
  sum_hammingWeight_range_eq_trollope 2 1 (by decide)
