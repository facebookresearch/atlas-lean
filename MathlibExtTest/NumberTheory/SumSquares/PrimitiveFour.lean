/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.PrimitiveFour

/-!
# Tests for primitive representations by four squares
-/

example : ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 ∧
    a.natAbs.gcd (b.natAbs.gcd (c.natAbs.gcd d.natAbs)) = 1 :=
  (Nat.exists_primitive_four_squares_iff (n := 4) (by decide)).2 (by decide)

example : ¬ ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 8 ∧
    a.natAbs.gcd (b.natAbs.gcd (c.natAbs.gcd d.natAbs)) = 1 :=
  fun h => (Nat.exists_primitive_four_squares_iff (n := 8) (by decide)).1 h (by decide)
