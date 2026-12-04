/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic

/-!
# The radix-2 even/odd split of a discrete Fourier-type sum

For any `w : ℂ` and coefficients `f`, the sum `∑_{k < 2·2^m} f k w^(j k)` splits into its even- and
odd-indexed parts: `∑_{k < 2^m} f (2k) (w²)^(j k) + w^j ∑_{k < 2^m} f (2k+1) (w²)^(j k)` (the
Cooley–Tukey step).

## Main declarations

* `Complex.sum_range_two_mul_pow_mul_eq_even_add_odd`
-/

@[expose] public section

open scoped BigOperators

namespace Complex

/-- The radix-2 (Cooley–Tukey) split: `∑_{k < 2 · 2^m} f k * w^(j k)` equals the even-indexed sum in `w²`
plus `w^j` times the odd-indexed sum in `w²`. -/
theorem sum_range_two_mul_pow_mul_eq_even_add_odd (m j : ℕ) (w : ℂ) (f : ℕ → ℂ) :
    (Finset.range (2 * 2 ^ m)).sum (fun k => f k * w ^ (j * k)) =
      (Finset.range (2 ^ m)).sum
          (fun k => f (2 * k) * (w ^ 2) ^ (j * k)) +
        w ^ j * (Finset.range (2 ^ m)).sum
          (fun k => f (2 * k + 1) * (w ^ 2) ^ (j * k)) := by
  have sum_even_odd (a : ℕ → ℂ) :
      ∀ n : ℕ,
        (Finset.range (2 * n)).sum a =
          (Finset.range n).sum (fun k => a (2 * k)) +
            (Finset.range n).sum (fun k => a (2 * k + 1)) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        calc
          (Finset.range (2 * Nat.succ n)).sum a =
              (Finset.range (2 * n)).sum a +
                a (2 * n) + a (2 * n + 1) := by
                  rw [show 2 * Nat.succ n = (2 * n + 1) + 1 by omega]
                  rw [Finset.sum_range_succ, Finset.sum_range_succ]
          _ = ((Finset.range n).sum (fun k => a (2 * k)) +
                (Finset.range n).sum (fun k => a (2 * k + 1))) +
                a (2 * n) + a (2 * n + 1) := by
                  rw [ih]
          _ = (Finset.range (Nat.succ n)).sum (fun k => a (2 * k)) +
                (Finset.range (Nat.succ n)).sum
                  (fun k => a (2 * k + 1)) := by
                  simp only [Finset.sum_range_succ]
                  ring
  have heven (k : ℕ) :
      w ^ (j * (2 * k)) = (w ^ 2) ^ (j * k) := by
    calc
      w ^ (j * (2 * k)) = w ^ (2 * (j * k)) := by
        congr 1
        ring
      _ = (w ^ 2) ^ (j * k) := by
        rw [pow_mul]
  have hodd (k : ℕ) :
      w ^ (j * (2 * k + 1)) =
        w ^ j * (w ^ 2) ^ (j * k) := by
    calc
      w ^ (j * (2 * k + 1)) = w ^ (j + 2 * (j * k)) := by
        congr 1
        ring
      _ = w ^ j * w ^ (2 * (j * k)) := by
        rw [pow_add]
      _ = w ^ j * (w ^ 2) ^ (j * k) := by
        rw [pow_mul]
  rw [sum_even_odd (fun k => f k * w ^ (j * k)) (2 ^ m)]
  refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro k hk
    rw [heven k]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hodd k]
    ring

end Complex
