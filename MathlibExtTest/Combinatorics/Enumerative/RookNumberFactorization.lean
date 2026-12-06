/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RookNumberFactorization

open MetaMathlibExt

-- The board `(1, 2)` has one placement of two rooks.
example : levelRookNumber 1 [1, 2] 2 = 1 := by decide

-- Both sides at `x = 5` for the board `(1, 2, 2)`: `6 * 6 * 5 = 180`.
example : ∑ k ∈ Finset.range 4,
    (levelRookNumber 1 [1, 2, 2] k : ℤ) * mFallingFactorial 5 (3 - k) 1 = 180 := by
  exact (rookNumber_factorization [1, 2, 2] (by decide) 5).trans (by decide)
