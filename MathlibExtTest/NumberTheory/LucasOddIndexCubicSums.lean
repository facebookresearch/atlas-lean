/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ChurchBicknellFibonacciConvolution
import MathlibExt.NumberTheory.LucasOddIndexCubicSums

/-!
# Tests for cubic series over odd-indexed Lucas numbers

The first two terms of each series are checked against the stated total minus the uncanceled tail,
using only the public recurrence identities. The series equalities also exercise the public theorem.
-/

namespace MathlibExtTest.NumberTheory.LucasOddIndexCubicSums

open MetaMathlibExt

local notation "F[" n "]" => (Nat.fib n : ℝ)
local notation "L[" n "]" => (lucasNumber n : ℝ)

-- The centers are 3 and 5; the even-indexed tail starts at 6.
example : (4 * L[9] + 3 * L[3]) / (L[3] ^ 2 + 5) ^ 3 +
    (4 * L[15] + 3 * L[5]) / (L[5] ^ 2 + 5) ^ 3 = 1 / 27 - 1 / L[6] ^ 3 := by
  norm_num [cb_lucas_add_two, cb_lucas_zero, cb_lucas_one]

-- The odd-indexed tail starts with indices 5 and 7.
example : (8 * F[9] - 3 * F[3]) / (L[3] ^ 2 - 5) ^ 3 +
    (8 * F[15] - 3 * F[5]) / (L[5] ^ 2 - 5) ^ 3 =
    13 / 64 - 1 / 5 * (1 / L[5] ^ 3 + 1 / L[7] ^ 3) := by
  norm_num [cb_lucas_add_two, cb_lucas_zero, cb_lucas_one, Nat.fib_add_two]

example : ∑' n : ℕ, (4 * L[6 * (n + 1) + 3] + 3 * L[2 * (n + 1) + 1]) /
    (L[2 * (n + 1) + 1] ^ 2 + 5) ^ 3 = 1 / 27 :=
  tsum_lucas_cube_odd_index.1

example : ∑' n : ℕ, (8 * F[6 * (n + 1) + 3] - 3 * F[2 * (n + 1) + 1]) /
    (L[2 * (n + 1) + 1] ^ 2 - 5) ^ 3 = 13 / 64 :=
  tsum_lucas_cube_odd_index.2

end MathlibExtTest.NumberTheory.LucasOddIndexCubicSums
