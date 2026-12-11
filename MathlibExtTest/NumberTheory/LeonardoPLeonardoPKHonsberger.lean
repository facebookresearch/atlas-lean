/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPLeonardoPKHonsberger

namespace MathlibExtTest.NumberTheory.LeonardoPLeonardoPKHonsberger

open MathlibExt.NumberTheory.LeonardoPWanted

-- Mixed signs: with `p = 4`, `m = 3` and `n = 2` both sums contain `-k` and `1` terms.
example : leonardoPK 4 2 3 * leonardoPK 4 2 3 +
    ∑ i ∈ Finset.Icc (1 : ℕ) 4, leonardoPKZ 4 2 ((3 : ℤ) - i) *
      leonardoPKZ 4 2 ((2 : ℤ) - 4 + i) = -1 := by
  calc
    _ = ((2 : ℤ) + 1) * leonardoPK 4 2 (3 + 2 + 1) -
        (2 : ℤ) * (leonardoPK 4 2 (3 + 4) + leonardoPK 4 2 (2 + 4 + 1)) +
        (4 : ℤ) * 2 ^ 2 + (2 : ℤ) :=
      leonardoPK_honsberger 4 2 3 2 (by decide) (by decide) (by decide) (by decide)
    _ = -1 := by decide

-- All nonnegative arguments beyond the initial block, with `p = 2`.
example : leonardoPK 2 3 4 * leonardoPK 2 3 6 +
    ∑ i ∈ Finset.Icc (1 : ℕ) 2, leonardoPKZ 2 3 ((4 : ℤ) - i) *
      leonardoPKZ 2 3 ((5 : ℤ) - 2 + i) = 247 := by
  calc
    _ = ((3 : ℤ) + 1) * leonardoPK 2 3 (4 + 5 + 1) -
        (3 : ℤ) * (leonardoPK 2 3 (4 + 2) + leonardoPK 2 3 (5 + 2 + 1)) +
        (2 : ℤ) * 3 ^ 2 + (3 : ℤ) :=
      leonardoPK_honsberger 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
    _ = 247 := by decide

-- Outside both bounds `p ≤ m + 1` and `p ≤ n + 2`: with `p = 4` and `m = n = 1` the arguments
-- reach `1 - p = -3`. The left side is checked directly, then through the theorem.
example : leonardoPK 4 2 1 * leonardoPK 4 2 2 +
    ∑ i ∈ Finset.Icc (1 : ℕ) 4, leonardoPKZ 4 2 ((1 : ℤ) - i) *
      leonardoPKZ 4 2 ((1 : ℤ) - 4 + i) = -1 := by
  decide

example : leonardoPK 4 2 1 * leonardoPK 4 2 2 +
    ∑ i ∈ Finset.Icc (1 : ℕ) 4, leonardoPKZ 4 2 ((1 : ℤ) - i) *
      leonardoPKZ 4 2 ((1 : ℤ) - 4 + i) = -1 := by
  calc
    _ = ((2 : ℤ) + 1) * leonardoPK 4 2 (1 + 1 + 1) -
        (2 : ℤ) * (leonardoPK 4 2 (1 + 4) + leonardoPK 4 2 (1 + 4 + 1)) +
        (4 : ℤ) * 2 ^ 2 + (2 : ℤ) :=
      leonardoPK_honsberger 4 2 1 1 (by decide) (by decide) (by decide) (by decide)
    _ = -1 := by decide

end MathlibExtTest.NumberTheory.LeonardoPLeonardoPKHonsberger
