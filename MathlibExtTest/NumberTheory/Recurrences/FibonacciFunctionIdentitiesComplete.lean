/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciFunctionIdentitiesComplete
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.Recurrences.FibonacciFunctionIdentitiesComplete

open MetaMathlibExt

-- Positive checks at concrete parameters for all four theorems.

example :
    (Nat.fib 2 : ℝ) ^ 3 * ∑ j ∈ Finset.range 4,
        (-1 : ℝ) ^ ((2 + 1) * (3 + j)) * j * ((3 + j).choose (2 * j) : ℝ) *
          (lucasNumber 2 : ℝ) ^ (2 * j) =
      1 / 10 * ((2 * 3 + 1) * (Nat.fib (2 * 2) : ℝ) * (lucasNumber ((2 * 3 + 1) * 2) : ℝ) -
        (Nat.fib ((2 * 3 + 1) * 2) : ℝ) * (lucasNumber 2 : ℝ) ^ 2) :=
  fib_cube_mul_sum_choose_lucas_pow 2 3

example :
    ∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) * (Nat.fib (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((Nat.fib (k + 2) : ℝ) ^ 4 - 1) =
        5 / 6 + (-1 : ℝ) ^ (3 + 1) / 2 *
          ((Nat.fib (2 * 3 + 3) : ℝ) / ((Nat.fib (3 + 1) : ℝ) * (Nat.fib (3 + 2) : ℝ)) -
            (Nat.fib (2 * 3 + 5) : ℝ) / ((Nat.fib (3 + 2) : ℝ) * (Nat.fib (3 + 3) : ℝ)) +
            (Nat.fib (2 * 3 + 7) : ℝ) / ((Nat.fib (3 + 3) : ℝ) * (Nat.fib (3 + 4) : ℝ))) :=
  (alternating_sum_fib_sq_fib_div_fib_pow_four_sub 3).1

example :
    (fun _ : ℤ => (0 : ℝ)) 0 * ((0 : ℝ) + 0) + 0 * (0 + 0) =
      0 * (0 + 0) + 0 * (0 + 0) :=
  gibonacci_seed_lucas_like_identity (fun _ => 0) (fun _ => 0) (by simp) (by simp) 3 (-2)

example :
    (deriv (fun x : ℝ => ((((0 - 0 * ((1 - √(1 ^ 2 + 4)) / 2)) *
          ((1 + √(1 ^ 2 + 4)) / 2) ^ x : ℝ) : ℂ) -
        ((0 - 0 * ((1 + √(1 ^ 2 + 4)) / 2) : ℝ) : ℂ) *
          (((-((1 - √(1 ^ 2 + 4)) / 2)) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * (0 : ℤ) + 1) * x * Complex.I)) / (√(1 ^ 2 + 4) : ℝ))
      (2 : ℤ)).re =
      ((0 : ℝ) + 0) / √(1 ^ 2 + 4) * Real.log ((1 + √(1 ^ 2 + 4)) / 2) :=
  generalizedFibonacci_function_deriv_re (fun _ => 0) 1 (by simp)
    ((1 + √(1 ^ 2 + 4)) / 2) ((1 - √(1 ^ 2 + 4)) / 2) rfl rfl 0 2

-- Negative check: `gibonacci_seed_lucas_like_identity` fails if `G` does not satisfy the
-- gibonacci recurrence (e.g. `G = fun _ => 1`, `H = fun _ => 1`, `r = 1`).
example :
    (1 : ℝ) * (1 + 1) + 1 * (1 + 1) ≠ 1 * (1 + 1) + 2 * (1 + 1) := by
  norm_num

end MathlibExtTest.NumberTheory.Recurrences.FibonacciFunctionIdentitiesComplete
