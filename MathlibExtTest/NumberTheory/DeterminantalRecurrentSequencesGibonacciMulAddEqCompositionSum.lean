/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesGibonacciMulAddEqCompositionSum
import Mathlib.Tactic.NormNum

/-!
# Tests for `gibonacci_mul_add_eq_composition_sum`

Most instances use the Fibonacci seeds $y = 0$, $z = 1$ and the step $\ell = 2$, where
$L_2 = 3$ and the admissible roots are $E = \pm 1$ for even $m$ and $E = \pm i$ for odd $m$.
They cover both parities of $m$ and both alternatives of the side condition, including an offset
where one of the two roots is excluded. The last instance uses the seeds $y = 10$, $z = 3$ and the
odd step $\ell = 1$.
-/

namespace MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesGibonacciMulAddEqCompositionSum

open MetaMathlibExt

-- Even offset `m = 4 ≥ ℓ + 2`, through the first alternative of the side condition, `E = 1`.
example (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 * n + 4) : ℂ) = 20 ^ (n - 1) / (8 ^ ((n : ℤ) - 2) * (-2) ^ n) *
      ∑ c : Composition n, (-(1 / 5) : ℂ) ^ (n - c.length) *
        ∏ i : Fin c.length, ((c.blocksFun i : ℂ) - 3) := by
  have h := gibonacci_mul_add_eq_composition_sum 0 1 le_rfl zero_le_one (Or.inr one_ne_zero)
    2 4 (by norm_num) 1 (by norm_num [gibonacciNumber, lucasNumber, Nat.even_iff])
    (Or.inl le_rfl) n hn
  simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
  rw [h, show Nat.fib 6 = 8 from rfl, show Nat.fib 4 = 3 from rfl,
    show lucasNumber 2 = 3 from rfl]
  norm_num

-- Even offset `m = 2 < ℓ + 2`: the root `E = 1` makes `B = 0`, so the side condition fails ...
example : ¬ (2 + 2 ≤ 2 ∨ (gibonacciNumber 0 1 (2 + 2) : ℂ) *
    ((-1) ^ (2 + 1) * gibonacciNumber 0 1 2 + 1) ≠ 0) := by
  norm_num [gibonacciNumber]

-- ... and the identity holds with the other root `E = -1`.
example (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 * n + 2) : ℂ) = 5 ^ (n - 1) / (3 ^ ((n : ℤ) - 2) * (-2) ^ n) *
      ∑ c : Composition n, (-(4 / 5) : ℂ) ^ (n - c.length) *
        ∏ i : Fin c.length, (-(c.blocksFun i : ℂ) - 1) := by
  have h := gibonacci_mul_add_eq_composition_sum 0 1 le_rfl zero_le_one (Or.inr one_ne_zero)
    2 2 (by norm_num) (-1) (by norm_num [gibonacciNumber])
    (Or.inr (by norm_num [gibonacciNumber])) n hn
  simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
  rw [h, show Nat.fib 4 = 3 from rfl, show Nat.fib 2 = 1 from rfl,
    show lucasNumber 2 = 3 from rfl]
  norm_num

-- Odd offset `m = 1 < ℓ + 2`, through the second alternative of the side condition, `E = i`.
example (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 * n + 1) : ℂ) = (4 + 2 * Complex.I) ^ (n - 1) /
        (2 ^ ((n : ℤ) - 2) * (-1 + Complex.I) ^ n) *
      ∑ c : Composition n, (-(-1 + Complex.I) ^ 2 / (4 + 2 * Complex.I)) ^ (n - c.length) *
        ∏ i : Fin c.length, (Complex.I * (c.blocksFun i : ℂ) - 1) := by
  have h := gibonacci_mul_add_eq_composition_sum 0 1 le_rfl zero_le_one (Or.inr one_ne_zero)
    2 1 (by norm_num) Complex.I (by norm_num [gibonacciNumber, lucasNumber])
    (Or.inr (by norm_num [gibonacciNumber, Complex.ext_iff])) n hn
  simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
  rw [h, show Nat.fib 3 = 2 from rfl, show Nat.fib 1 = 1 from rfl,
    show lucasNumber 2 = 3 from rfl]
  norm_num

-- The case `n = 2` with `m = 1`: the three compositions of `2` give `F₅ = 5`.
example : (Nat.fib 5 : ℂ) = (4 + 2 * Complex.I) / (-1 + Complex.I) ^ 2 *
    ∑ c : Composition 2, (-(-1 + Complex.I) ^ 2 / (4 + 2 * Complex.I)) ^ (2 - c.length) *
      ∏ i : Fin c.length, (Complex.I * (c.blocksFun i : ℂ) - 1) := by
  have h := gibonacci_mul_add_eq_composition_sum 0 1 le_rfl zero_le_one (Or.inr one_ne_zero)
    2 1 (by norm_num) Complex.I (by norm_num [gibonacciNumber, lucasNumber])
    (Or.inr (by norm_num [gibonacciNumber, Complex.ext_iff])) 2 (by norm_num)
  simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
  rw [h, show Nat.fib 3 = 2 from rfl, show Nat.fib 1 = 1 from rfl,
    show lucasNumber 2 = 3 from rfl]
  norm_num

-- Seeds `y = 10`, `z = 3` and the odd step `ℓ = 1`, with `m = 0` and `E = 11`, at `n = 3`:
-- `E ^ 2 = y ^ 2 + y z - z ^ 2 = 121`, and the sum gives `G₃ = 16`.
example : (45 : ℂ) ^ 2 / (3 * 21 ^ 3) *
    ∑ c : Composition 3, (-(21 ^ 2) / 45 : ℂ) ^ (3 - c.length) *
      ∏ i : Fin c.length, (11 * (c.blocksFun i : ℂ) + 10) = 16 := by
  have h := gibonacci_mul_add_eq_composition_sum 10 3 (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) 1 0 le_rfl 11 (by norm_num [gibonacciNumber, lucasNumber])
    (Or.inr (by norm_num [gibonacciNumber])) 3 (by norm_num)
  norm_num [gibonacciNumber, lucasNumber] at h ⊢
  exact h.symm

end MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesGibonacciMulAddEqCompositionSum
