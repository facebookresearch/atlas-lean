/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DicksonTwoSquareDivisors

-- x^2 + 2y^2 = 1 has the solutions (±1, 0); the only divisor 1 is congruent to 1 mod 8.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = ((1 : ℕ) : ℤ)} : ℤ) = 2 := by
  rw [MetaMathlibExt.card_sq_add_two_mul_sq_eq 1 (by norm_num)]
  decide +kernel

-- x^2 + 2y^2 = 5 has no solutions: the divisors 1 and 5 cancel modulo 8.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = ((5 : ℕ) : ℤ)} : ℤ) = 0 := by
  rw [MetaMathlibExt.card_sq_add_two_mul_sq_eq 5 (by norm_num)]
  decide +kernel

-- x^2 + 2y^2 = 3 has the four solutions (±1, ±1).
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = ((3 : ℕ) : ℤ)} : ℤ) = 4 := by
  rw [MetaMathlibExt.card_sq_add_two_mul_sq_eq 3 (by norm_num)]
  decide +kernel
