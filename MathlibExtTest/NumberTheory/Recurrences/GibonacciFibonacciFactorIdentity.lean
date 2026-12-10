/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciFactorIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Ring

/-! # Tests for `MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciFactorIdentity` -/

namespace MetaMathlibExt.gibonacci_mul_add_neg_one_pow_eq_fib_mul.Tests

/-- The signed Fibonacci numbers, cast to `ℝ`, form a gibonacci sequence with seeds `0` and `1`,
so the hypotheses of the identity are satisfiable. -/
private theorem fib_add_two (j : ℤ) : (Int.fib (j + 2) : ℝ) = Int.fib (j + 1) + Int.fib j := by
  rw [Int.fib_add_two]
  push_cast
  ring

/-- The Lucas numbers `L_j = F_(j-1) + F_(j+1)` form a gibonacci sequence with seeds `2`
and `1`. -/
private theorem lucas_add_two (j : ℤ) :
    (Int.fib (j + 2 - 1) + Int.fib (j + 2 + 1) : ℝ) =
      (Int.fib (j + 1 - 1) + Int.fib (j + 1 + 1) : ℝ) + (Int.fib (j - 1) + Int.fib (j + 1)) := by
  have h1 := fib_add_two (j - 1)
  have h2 := fib_add_two (j + 1)
  have h3 := fib_add_two j
  rw [show j - 1 + 2 = j + 2 - 1 by ring, show j - 1 + 1 = j by ring] at h1
  rw [show j + 1 + 2 = j + 2 + 1 by ring, show j + 1 + 1 = j + 2 by ring] at h2
  rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring]
  linarith

-- At shift `k = -2` the addition formula recovers one backward step of the recurrence.
example (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (s : ℤ) :
    G (s + 1) - G s = G (s - 1) := by
  simpa [sub_eq_add_neg, show (-2 : ℤ) + s + 1 = s - 1 by ring] using
    fib_mul_gibonacci_add_eq_gibonacci G hG (-2) s

-- Test section: with `G = H = F` the identity reads
-- `F_s F_(k+r) + (-1)^(r-1) F_(s-r) F_k = F_r F_(k+s)`.
example (r s k : ℤ) :
    (Int.fib s : ℝ) * Int.fib (k + r) + (-1 : ℝ) ^ (r - 1) * Int.fib (s - r) * Int.fib k =
      Int.fib r * Int.fib (k + s) := by
  simpa using gibonacci_mul_add_neg_one_pow_eq_fib_mul (fun j => (Int.fib j : ℝ))
    (fun j => (Int.fib j : ℝ)) fib_add_two fib_add_two r s k

-- Test section: d'Ocagne's identity `F_m F_(n+1) - F_(m+1) F_n = (-1)^n F_(m-n)`, the case
-- `G = H = F`, `k = 1` (the paper's identity generalizes it), for all integers `m` and `n`.
example (m n : ℤ) :
    (Int.fib m : ℝ) * Int.fib (n + 1) - Int.fib (m + 1) * Int.fib n =
      (-1 : ℝ) ^ n * Int.fib (m - n) := by
  have h := gibonacci_mul_add_neg_one_pow_eq_fib_mul (fun j => (Int.fib j : ℝ))
    (fun j => (Int.fib j : ℝ)) fib_add_two fib_add_two n m 1
  simp only [Int.fib_zero, Int.fib_one, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
    zero_add, mul_one] at h
  rw [show (1 : ℤ) + n = n + 1 by ring, show (1 : ℤ) + m = m + 1 by ring] at h
  have hpow : (-1 : ℝ) ^ n = -(-1 : ℝ) ^ (n - 1) := by
    rw [show n = (n - 1) + 1 by ring, zpow_add_one₀ (by norm_num)]
    ring_nf
  rw [hpow]
  linear_combination h

-- Test section: a second sequence with other seeds. With `G = F` and `H = L` the identity reads
-- `L_s F_(k+r) + (-1)^(r-1) L_(s-r) F_k = F_r L_(k+s)`.
example (r s k : ℤ) :
    (Int.fib (s - 1) + Int.fib (s + 1) : ℝ) * Int.fib (k + r) +
        (-1 : ℝ) ^ (r - 1) * (Int.fib (s - r - 1) + Int.fib (s - r + 1) : ℝ) * Int.fib k =
      Int.fib r * (Int.fib (k + s - 1) + Int.fib (k + s + 1) : ℝ) := by
  simpa using gibonacci_mul_add_neg_one_pow_eq_fib_mul (fun j => (Int.fib j : ℝ))
    (fun j => (Int.fib (j - 1) + Int.fib (j + 1) : ℝ)) fib_add_two lucas_add_two r s k

-- Test section: a negative index. At `r = -1`, where `(-1)^(r-1) = 1` and `F_(-1) = 1`, the
-- identity says that `G_(k-1) H_s + G_k H_(s+1)` depends only on `k + s`.
example (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (s k : ℤ) :
    G (k - 1) * H s + G k * H (s + 1) = G 0 * H (k + s - 1) + G 1 * H (k + s) := by
  have h := gibonacci_mul_add_neg_one_pow_eq_fib_mul G H hG hH (-1) s k
  rw [show s - -1 = s + 1 by ring, show k + -1 = k - 1 by ring] at h
  norm_num at h
  linarith

private noncomputable def fourIndexLhs (G H : ℤ → ℝ) (k r s t : ℤ) : ℝ :=
  (Int.fib s : ℝ) * (G 0 * H (k + r + t - 1) + G 1 * H (k + r + t)) -
    (-1 : ℝ) ^ r * (Int.fib (s - r) : ℝ) * G k * (H (t + 1) + H (t - 1)) +
    (-1 : ℝ) ^ r * G k * H (s - r + t)

private noncomputable def fourIndexRhs (G H : ℤ → ℝ) (k r s t : ℤ) : ℝ :=
  G (k + s) * H (r + t)

-- The three summands are 8, 6, and -4 in the first test and 6, -4, and -1 in the second.
-- The second test exercises both a negative exponent r and a negative difference s - r.
example :
    let F : ℤ → ℝ := fun j => (Int.fib j : ℝ)
    (fourIndexLhs F F 3 1 2 2 = 10 ∧ fourIndexRhs F F 3 1 2 2 = 10) ∧
      (fourIndexLhs F F 2 (-1) (-3) 3 = 1 ∧ fourIndexRhs F F 2 (-1) (-3) 3 = 1) := by
  intro F
  have h3 : Int.fib 3 = 2 := by
    calc
      Int.fib 3 = Int.fib 1 + Int.fib 2 := Int.fib_add_two 1
      _ = 2 := by norm_num [Int.fib_one, Int.fib_two]
  have h4 : Int.fib 4 = 3 := by
    calc
      Int.fib 4 = Int.fib 2 + Int.fib 3 := Int.fib_add_two 2
      _ = 3 := by norm_num [Int.fib_two, h3]
  have h5 : Int.fib 5 = 5 := by
    calc
      Int.fib 5 = Int.fib 3 + Int.fib 4 := Int.fib_add_two 3
      _ = 5 := by norm_num [h3, h4]
  have h6 : Int.fib 6 = 8 := by
    calc
      Int.fib 6 = Int.fib 4 + Int.fib 5 := Int.fib_add_two 4
      _ = 8 := by norm_num [h4, h5]
  have hm3 : Int.fib (-3) = 2 := by
    calc
      Int.fib (-3) = Int.fib (-1) - Int.fib (-2) :=
        Int.fib_eq_fib_add_two_sub_fib_add_one (-3)
      _ = 2 := by norm_num [Int.fib_neg_one, Int.fib_neg_two]
  norm_num [fourIndexLhs, fourIndexRhs, F, Int.fib_zero, Int.fib_one, Int.fib_two,
    Int.fib_neg_one, Int.fib_neg_two, h3, h4, h5, h6, hm3]

-- Apply the public theorem to two distinct sequences, Fibonacci and Lucas.
example :
    let F : ℤ → ℝ := fun j => (Int.fib j : ℝ)
    let L : ℤ → ℝ := fun j => (Int.fib (j - 1) + Int.fib (j + 1) : ℝ)
    fourIndexLhs F L 2 (-1) (-3) 3 = fourIndexRhs F L 2 (-1) (-3) 3 := by
  intro F L
  exact gibonacci_product_four_index_identity F L fib_add_two lucas_add_two 2 (-1) (-3) 3

-- At `n = 1`, the six terms for four copies of Fibonacci with zero shifts are
-- `0, 5, -10, 160, -405, 625`; the other side is `25 * (16 - 1)`.
example :
    (∑ j ∈ Finset.range 6, -(-1 : ℝ) ^ j * ((5 : ℕ).choose j : ℝ) *
      (Int.fib (j : ℤ) : ℝ) ^ 4) = 375 ∧
      (25 : ℝ) * ((Int.fib 3 : ℝ) ^ 4 - (Int.fib 2 : ℝ) ^ 4) = 375 := by
  have h3 : Nat.fib 3 = 2 := by decide
  have h4 : Nat.fib 4 = 3 := by decide
  have h5 : Nat.fib 5 = 5 := by decide
  have hi3 : Int.fib 3 = 2 := by decide
  norm_num [Finset.sum_range_succ, Int.fib_zero, Int.fib_one, Int.fib_two, h3, h4, h5, hi3,
    Nat.choose]

-- A client uses a nonzero binomial parameter, two sequences and a negative shift.
example :
    let F : ℤ → ℝ := fun j => (Int.fib j : ℝ)
    let L : ℤ → ℝ := fun j => (Int.fib (j - 1) + Int.fib (j + 1) : ℝ)
    (∑ j ∈ Finset.range 6, -(-1 : ℝ) ^ j * ((5 : ℕ).choose j : ℝ) *
      F (j - 1) * L j * F (j + 1) * L (j + 2)) =
      25 * (F 2 * L 3 * F 4 * L 5 - F 1 * L 2 * F 3 * L 4) := by
  intro F L
  simpa [Int.add_neg_eq_sub] using
    alternating_binomial_sum_four_gibonacci_product F L F L fib_add_two lucas_add_two fib_add_two
      lucas_add_two 1 (-1) 0 1 2

-- With k = -2 and r = -1, the products F_(j-2)^3 L_(j-1) at j = 0, …, 5 are
-- 1, 2, 0, 3, 4, 56. Both the binomial sum and 25 times the shifted difference give 75.
example :
    let L : ℤ → ℝ := fun j => (Int.fib (j - 1) + Int.fib (j + 1) : ℝ)
    (∑ j ∈ Finset.range 6, -(-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (Int.fib ((j : ℤ) - 2) : ℝ) ^ 3 * L ((j : ℤ) - 1)) = 75 ∧
      25 * ((Int.fib 1 : ℝ) ^ 3 * L 2 - (Int.fib 0 : ℝ) ^ 3 * L 1) = 75 := by
  intro L
  have h3 : Int.fib 3 = 2 := by decide
  norm_num [Finset.sum_range_succ, Nat.choose, L, Int.fib_neg_two, Int.fib_neg_one,
    Int.fib_zero, Int.fib_one, Int.fib_two, h3]

-- A client can use the identity with a sequence whose seeds differ from Fibonacci's.
example :
    let L : ℤ → ℝ := fun j => (Int.fib (j - 1) + Int.fib (j + 1) : ℝ)
    (∑ j ∈ Finset.range 6, -(-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (Int.fib ((j : ℤ) + (-2)) : ℝ) ^ 3 * L ((j : ℤ) + (-1))) =
      25 * ((Int.fib 1 : ℝ) ^ 3 * L 2 - (Int.fib 0 : ℝ) ^ 3 * L 1) := by
  intro L
  simpa only [Nat.cast_one, pow_one, Int.reduceMul, Int.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
    using alternating_binomial_sum_fib_cube_mul_gibonacci L lucas_add_two 1 (-2) (-1)

end MetaMathlibExt.gibonacci_mul_add_neg_one_pow_eq_fib_mul.Tests
