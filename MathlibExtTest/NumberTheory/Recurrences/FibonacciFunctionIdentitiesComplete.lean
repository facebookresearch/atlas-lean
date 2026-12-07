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

private def fibInt : ℤ → ℝ
  | Int.ofNat n => (Nat.fib n : ℝ)
  | Int.negSucc n => (-1 : ℝ) ^ n * (Nat.fib (n + 1) : ℝ)

private theorem fibInt_rec (j : ℤ) : fibInt (j + 2) = fibInt (j + 1) + fibInt j := by
  cases j with
  | ofNat n =>
    change (Nat.fib (n + 2) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ)
    rw [Nat.fib_add_two]
    push_cast
    ring
  | negSucc n =>
    match n with
    | 0 =>
      change (Nat.fib 1 : ℝ) = (Nat.fib 0 : ℝ) + (-1 : ℝ) ^ 0 * (Nat.fib 1 : ℝ)
      norm_num [Nat.fib]
    | 1 =>
      change (Nat.fib 0 : ℝ) =
        (-1 : ℝ) ^ 0 * (Nat.fib 1 : ℝ) + (-1 : ℝ) ^ 1 * (Nat.fib 2 : ℝ)
      norm_num [Nat.fib]
    | m + 2 =>
      change (-1 : ℝ) ^ m * (Nat.fib (m + 1) : ℝ) =
        (-1 : ℝ) ^ (m + 1) * (Nat.fib (m + 2) : ℝ) +
          (-1 : ℝ) ^ (m + 2) * (Nat.fib (m + 3) : ℝ)
      have h : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      rw [h, pow_succ, pow_succ]
      push_cast
      ring

example :
    fibInt 0 * (fibInt (2 + 3) + fibInt (2 + 3 - 2)) +
        fibInt 1 * (fibInt (2 + 3 + 1) + fibInt (2 + 3 - 1)) =
      fibInt 2 * (fibInt 3 + fibInt (3 - 2)) +
        fibInt (2 + 1) * (fibInt (3 + 1) + fibInt (3 - 1)) :=
  gibonacci_seed_lucas_like_identity fibInt fibInt fibInt_rec fibInt_rec 3 2

example :
    (deriv (fun x : ℝ => ((((fibInt 1 - fibInt 0 * ((1 - √(1 ^ 2 + 4)) / 2)) *
          ((1 + √(1 ^ 2 + 4)) / 2) ^ x : ℝ) : ℂ) -
        ((fibInt 1 - fibInt 0 * ((1 + √(1 ^ 2 + 4)) / 2) : ℝ) : ℂ) *
          (((-((1 - √(1 ^ 2 + 4)) / 2)) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * (0 : ℤ) + 1) * x * Complex.I)) / (√(1 ^ 2 + 4) : ℝ))
      ((1 : ℤ) : ℝ)).re =
      Real.log ((1 + √5) / 2) / √5 := by
  have h := generalizedFibonacci_function_deriv_re fibInt 1
    (fun j => by simpa using fibInt_rec j)
    ((1 + √(1 ^ 2 + 4)) / 2) ((1 - √(1 ^ 2 + 4)) / 2) rfl rfl 0 1
  rw [h]
  norm_num [fibInt, Nat.fib]
  ring

-- Negative check: `gibonacci_seed_lucas_like_identity` fails if `G` does not satisfy the
-- gibonacci recurrence (`G = fun _ => 1`, `H = fibInt`, `k = 2`, `r = 1`: LHS = 7 ≠ 4 = RHS).
example :
    let G : ℤ → ℝ := fun _ => 1
    (∀ j : ℤ, fibInt (j + 2) = fibInt (j + 1) + fibInt j) ∧
      G 0 * (fibInt (1 + 2) + fibInt (1 + 2 - 2)) +
        G 1 * (fibInt (1 + 2 + 1) + fibInt (1 + 2 - 1)) ≠
      G 1 * (fibInt 2 + fibInt (2 - 2)) +
        G (1 + 1) * (fibInt (2 + 1) + fibInt (2 - 1)) := by
  refine ⟨fibInt_rec, ?_⟩
  norm_num [fibInt, Nat.fib]

end MathlibExtTest.NumberTheory.Recurrences.FibonacciFunctionIdentitiesComplete
