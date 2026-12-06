/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TakagiDyadicHammingSum

/-! # Tests for cumulative binary digit sums via the Takagi function -/

open Finset MetaMathlibExt

-- `k = 2`, `r = 1`: `n = 5`, `S₁(5) = 0 + 1 + 1 + 2 + 1 = 5` and `δ(5) = 2`, so
-- `(5 * 2 + 2 * 1 - 2) / 2 = 5`.
example : (∑ i ∈ range 5, (Nat.digits 2 i).sum) = 5 := by decide

example : dcDNodes (2 ^ 2 + 1) = 2 := by decide +kernel

-- A client can read off the third form of the identity at `k = 2`, `r = 1`.
example :
    ((∑ i ∈ range (2 ^ 2 + 1), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      (((2 ^ 2 + 1 : ℕ) : ℝ) * (2 : ℕ) + 2 * (1 : ℕ) - dcDNodes (2 ^ 2 + 1)) / 2 :=
  (sum_hammingWeight_range_eq_takagi_dcDNodes 2 1 (by decide)).2.2

-- The first two forms agree with the third at `k = 3`, `r = 0`.
example :
    ((∑ i ∈ range (2 ^ 3 + 0), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      (((2 ^ 3 + 0 : ℕ) : ℝ) * (3 : ℕ) +
        2 ^ 3 * (2 * (((0 : ℕ) : ℝ) / 2 ^ 3) - takagiNewdef 0 (((3 : ℕ) : ℤ) - 1))) / 2 :=
  (sum_hammingWeight_range_eq_takagi_dcDNodes 3 0 (by decide)).1
