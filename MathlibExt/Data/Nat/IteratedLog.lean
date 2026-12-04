/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log

/-!
# The natural-number iterated logarithm

`Nat.iteratedLog b n` counts how many applications of the floor logarithm `Nat.log b` take `n`
to at most one. The base-two definition and bounds were promoted from the Formal-Math repository's FormalizedPapers
formalization of Balliu et al., *Asynchronous Fault-Tolerant Distributed Proper Coloring of
Graphs* (arXiv:2408.10971).
-/

public section

namespace Nat

/-- The log-star count in base `b`, stopping when the input is at most one.
For `b ≤ 1`, inputs greater than one take one step because `Nat.log b` is zero. -/
@[expose] def iteratedLog (b n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0 else iteratedLog b (Nat.log b n) + 1
termination_by n
decreasing_by
  exact Nat.log_lt_self b (by omega)

/-- The iterated logarithm stops immediately at an input at most one. -/
theorem iteratedLog_of_right_le_one {b n : ℕ} (hn : n ≤ 1) : iteratedLog b n = 0 := by
  rw [iteratedLog, dite_eq_left hn]

/-- The iterated logarithm of zero is zero. -/
@[simp] theorem iteratedLog_zero_right (b : ℕ) : iteratedLog b 0 = 0 :=
  iteratedLog_of_right_le_one (by decide)

/-- The iterated logarithm of one is zero. -/
@[simp] theorem iteratedLog_one_right (b : ℕ) : iteratedLog b 1 = 0 :=
  iteratedLog_of_right_le_one (by decide)

/-- At an input greater than one, take one floor logarithm step in base `b`. -/
theorem iteratedLog_of_one_lt {b n : ℕ} (hn : 1 < n) :
    iteratedLog b n = iteratedLog b (Nat.log b n) + 1 := by
  conv_lhs => rw [iteratedLog, dite_eq_right (Nat.not_le.mpr hn)]

/-- For every base, the iterated logarithm is monotone in the input. -/
theorem iteratedLog_monotone {b : ℕ} : Monotone (iteratedLog b) := by
  intro a n h
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases ha : a ≤ 1
    · rw [iteratedLog_of_right_le_one ha]
      exact Nat.zero_le _
    · have hn : 1 < n := by omega
      rw [iteratedLog_of_one_lt (Nat.lt_of_not_ge ha), iteratedLog_of_one_lt hn]
      exact Nat.add_le_add_right
        (ih (Nat.log b n) (Nat.log_lt_self b (by omega)) (Nat.log_mono_right h)) 1

/-- For `1 < b`, starting at a seed of at least two, iterating `x ↦ b ^ x`
at log-star height exceeds `n`. -/
theorem lt_iterate_pow_iteratedLog {b : ℕ} (hb : 1 < b) (n s : ℕ) (hs : 2 ≤ s) :
    n < (fun x : ℕ => b ^ x)^[iteratedLog b n] s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [iteratedLog]
    split
    · simpa only [Function.iterate_zero_apply] using (by omega : n < s)
    · rename_i hn
      have ht := ih (Nat.log b n) (Nat.log_lt_self b (by omega))
      calc
        n < b ^ (Nat.log b n + 1) := Nat.lt_pow_succ_log_self hb _
        _ ≤ b ^ ((fun x : ℕ => b ^ x)^[iteratedLog b (Nat.log b n)] s) :=
          Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt ht)
        _ = (fun x : ℕ => b ^ x)^[iteratedLog b (Nat.log b n) + 1] s :=
          (Function.iterate_succ_apply' _ _ _).symm

/-- Taking the base-`b` iterated logarithm of `b ^ n` adds at most one step. -/
theorem iteratedLog_base_pow_le {b : ℕ} (n : ℕ) :
    iteratedLog b (b ^ n) ≤ iteratedLog b n + 1 := by
  by_cases hb : 1 < b
  · rw [iteratedLog]
    split
    · exact Nat.zero_le _
    · simp only [Nat.log_pow hb]
      exact le_rfl
  · have hpow : b ^ n ≤ 1 := by
      simpa only [Nat.one_pow] using Nat.pow_le_pow_left (Nat.le_of_not_gt hb) n
    rw [iteratedLog_of_right_le_one hpow]
    exact Nat.zero_le _

private theorem square_le_double_exp (t : ℕ) : t * t ≤ 2 ^ (2 ^ t) := by
  have ht : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
  calc
    t * t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul ht ht
    _ = 2 ^ (2 * t) := by rw [Nat.two_mul, Nat.pow_add]
    _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_pow (by omega : 2 ≠ 1) t)

/-- The base-two iterated logarithm of a product is at most the larger factor value plus two. -/
theorem iteratedLog_two_mul_le (a c : ℕ) :
    iteratedLog 2 (a * c) ≤ max (iteratedLog 2 a) (iteratedLog 2 c) + 2 := by
  have h : a * c ≤ 2 ^ (2 ^ max a c) :=
    (Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)).trans (square_le_double_exp _)
  have ht := (iteratedLog_monotone h).trans (iteratedLog_base_pow_le _)
  have hpow := iteratedLog_base_pow_le (b := 2) (max a c)
  have he : iteratedLog 2 (max a c) = max (iteratedLog 2 a) (iteratedLog 2 c) := by
    rcases le_total a c with hac | hca
    · rw [max_eq_right hac, max_eq_right (iteratedLog_monotone hac)]
    · rw [max_eq_left hca, max_eq_left (iteratedLog_monotone hca)]
  omega

/-- Raising a natural number to the `k`-th power adds at most `2 * k` base-two log-star steps. -/
theorem iteratedLog_two_pow_le (n k : ℕ) : iteratedLog 2 (n ^ k) ≤ iteratedLog 2 n + 2 * k := by
  induction k with
  | zero =>
    simpa only [Nat.pow_zero, iteratedLog_one_right, Nat.mul_zero, Nat.add_zero]
      using Nat.zero_le (iteratedLog 2 n)
  | succ k ih =>
    rw [Nat.pow_succ]
    have h := iteratedLog_two_mul_le (n ^ k) n
    omega

/-- An input bounded by `C * n ^ k` has base-two log-star bounded by that of `n` plus the displayed
additive bound in `C` and `k`. -/
theorem iteratedLog_two_le_of_le_mul_pow (C k n N : ℕ) (hN : N ≤ C * n ^ k) :
    iteratedLog 2 N ≤ iteratedLog 2 n + iteratedLog 2 C + 2 * k + 2 := by
  have h := (iteratedLog_monotone hN).trans (iteratedLog_two_mul_le C (n ^ k))
  have hp := iteratedLog_two_pow_le n k
  omega

end Nat
