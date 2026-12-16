/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# Sums of products over an antidiagonal

For a natural number `n`, the products `i j` over the pairs with `i + j = n` add up to
`(n ^ 3 - n) / 6`, the binomial coefficient `C(n + 1, 3)`.

## Main results

* `Finset.Nat.sum_antidiagonal_natCast_mul`: in a field of characteristic zero,
  `∑ (i, j) with i + j = n, i j = (n ^ 3 - n) / 6`.
-/

@[expose] public section

namespace Finset.Nat

/-- **Sum of the products over an antidiagonal.** In a field `K` of characteristic zero, for
every natural number `n`, `∑ (i, j) with i + j = n, i j = (n ^ 3 - n) / 6`.

Source: derived here, by induction on `n`. -/
theorem sum_antidiagonal_natCast_mul {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ p ∈ antidiagonal n, (p.1 : K) * p.2 = ((n : K) ^ 3 - n) / 6 := by
  have hT : ∀ m : ℕ, ∑ p ∈ antidiagonal m, (p.2 : K) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_antidiagonal_succ, ih]
      push_cast
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib, ih, hT]
    push_cast
    ring

end Finset.Nat
