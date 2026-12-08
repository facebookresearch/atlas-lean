/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumFibCubeOddIndex

/-!
# Tests for cubic-denominator series for odd-index Fibonacci numbers

The first two terms of each series are checked against the stated total minus
the uncanceled tail, using only the public recurrence identities. The series
equalities also exercise the public theorem.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumFibCubeOddIndex

open MetaMathlibExt

local notation "F[" n "]" => (Nat.fib n : ℝ)

local notation "L[" n "]" => (lucasNumber n : ℝ)

-- The centers are 3 and 5; the even-indexed tail starts at 6.
example : (4 * F[9] - 3 * F[3]) / (F[3] ^ 2 - 1) ^ 3 +
    (4 * F[15] - 3 * F[5]) / (F[5] ^ 2 - 1) ^ 3 = 5 - 5 / F[6] ^ 3 := by
  norm_num [Nat.fib_add_two]

-- For shift two, both initial indices (1 and 3) and both tail indices (5 and 7) matter.
example : (8 * L[9] + 3 * L[3]) / (F[3] ^ 2 + 1) ^ 3 +
    (8 * L[15] + 3 * L[5]) / (F[5] ^ 2 + 1) ^ 3 = 45 / 8 - 5 / F[5] ^ 3 - 5 / F[7] ^ 3 := by
  norm_num [lucasNumber, Nat.fib_add_two]

example : ∑' n : ℕ, (4 * F[6 * (n + 1) + 3] - 3 * F[2 * (n + 1) + 1]) /
    (F[2 * (n + 1) + 1] ^ 2 - 1) ^ 3 = 5 :=
  tsum_fib_cube_odd_index.1

example : ∑' n : ℕ, (8 * L[6 * (n + 1) + 3] + 3 * L[2 * (n + 1) + 1]) /
    (F[2 * (n + 1) + 1] ^ 2 + 1) ^ 3 = 45 / 8 :=
  tsum_fib_cube_odd_index.2

end MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumFibCubeOddIndex
