/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciLucasCubeDivisibility

open MetaMathlibExt

-- The statement includes the zero stride, where the divisor is zero.
example (n : ℕ) : 10 * (Nat.fib 0 : ℤ) ^ 3 ∣
    (2 * n + 1) * (Nat.fib (2 * 0) : ℤ) * (lucasNumber ((2 * n + 1) * 0) : ℤ) -
      (Nat.fib ((2 * n + 1) * 0) : ℤ) * (lucasNumber 0 : ℤ) ^ 2 :=
  ten_mul_fib_cube_dvd 0 n

-- At stride three the Fibonacci cube is not a unit.
example : (80 : ℤ) ∣ 1280 := by
  convert ten_mul_fib_cube_dvd 3 1 using 1 <;> decide
