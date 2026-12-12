/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.PrimitiveCounts

-- There are two unordered pairs at 65: (1,8) and (4,7).
example : Nat.card {z : ℤ × ℤ // 0 < z.1 ∧ z.1 < z.2 ∧
    z.1 ^ 2 + z.2 ^ 2 = ((65 : ℕ) : ℤ) ∧ z.1.gcd z.2 = 1} = 2 := by
  rw [(SumSquares.primitive_two_square_counts (n := 65) (by decide)).2.2]; decide +kernel

-- Though 45 has two-square representations, none is primitive.
example : Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = ((45 : ℕ) : ℤ) ∧ z.1.gcd z.2 = 1} = 0 := by
  rw [(SumSquares.primitive_two_square_counts (n := 45) (by decide)).1]; decide +kernel
