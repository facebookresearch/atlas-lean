/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.GCDStrata

example : Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = 100 ∧ z.1.gcd z.2 = 2} =
    Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = 25 ∧ z.1.gcd z.2 = 1} :=
  SumSquares.two_square_fixed_gcd (g := 2) (by decide) 25
