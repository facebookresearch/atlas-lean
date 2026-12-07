/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum.NatFib

/-!
# Interval sums of odd- and even-indexed Fibonacci numbers

For `0 < m < n`, neither `∑_{k=m}^{n} F_{2k+1}` nor `∑_{k=m}^{n} F_{2k}` is a Fibonacci number
`F_r` with `r > 0`. (They equal `F_{2n+2} - F_{2m}` and `F_{2n+1} - F_{2m-1}`, which lie strictly between
consecutive Fibonacci numbers.)

## Main declarations

* `Nat.sum_Icc_fib_odd_ne_fib_and_sum_Icc_fib_even_ne_fib`
-/

@[expose] public section

open scoped BigOperators

private lemma sum_even_fib (m n : ℕ) (hm : LT.lt 0 m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, Nat.fib (2 * k) =
      Nat.fib (2 * n + 1) - Nat.fib (2 * m - 1) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self]
      simp only [Finset.sum_singleton]
      apply Nat.eq_sub_of_add_eq
      have hrec := Nat.fib_add_one (n := 2 * m) (by omega)
      rw [show 2 * m + 1 = 2 * m + 1 by rfl] at hrec
      omega
  | succ n hmn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      apply Nat.eq_sub_of_add_eq
      have hle : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * n + 1) :=
        Nat.fib_mono (by omega)
      have hrec := Nat.fib_add_two (n := 2 * n + 1)
      have hidx : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by omega
      have hidx2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [hidx, hidx2]
      omega

private lemma sum_odd_fib (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, Nat.fib (2 * k + 1) =
      Nat.fib (2 * n + 2) - Nat.fib (2 * m) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self]
      simp only [Finset.sum_singleton]
      apply Nat.eq_sub_of_add_eq
      have hrec := Nat.fib_add_two (n := 2 * m)
      omega
  | succ n hmn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      apply Nat.eq_sub_of_add_eq
      have hle : Nat.fib (2 * m) ≤ Nat.fib (2 * n + 2) :=
        Nat.fib_mono (by omega)
      have hrec := Nat.fib_add_two (n := 2 * n + 2)
      have hidx : 2 * (n + 1) + 2 = 2 * n + 2 + 2 := by omega
      have hidx2 : 2 * (n + 1) + 1 = 2 * n + 2 + 1 := by omega
      rw [hidx, hidx2]
      omega

namespace Nat

/-- For `0 < m < n`, the sums `∑_{k ∈ [m, n]} F_{2k+1}` and `∑_{k ∈ [m, n]} F_{2k}` are not equal to any
Fibonacci number `F_r` with `r > 0`. -/
theorem sum_Icc_fib_odd_ne_fib_and_sum_Icc_fib_even_ne_fib (m n : ℕ) (hm : LT.lt 0 m)
    (hmn : LT.lt m n) :
    (∀ r : ℕ, LT.lt 0 r →
      (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k + 1)) ≠ Nat.fib r) ∧
    (∀ r : ℕ, LT.lt 0 r →
      (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k)) ≠ Nat.fib r) := by
  have hmnle : m ≤ n := by omega
  have hm2 : 2 ≤ 2 * m := by omega
  have heven_small : LT.lt (Nat.fib (2 * m - 1)) (Nat.fib (2 * n - 1)) := by
    by_cases hmone : m = 1
    · subst m
      change LT.lt 1 (Nat.fib (2 * n - 1))
      have hidx : 3 ≤ 2 * n - 1 := by omega
      have hle : Nat.fib 3 ≤ Nat.fib (2 * n - 1) := Nat.fib_mono hidx
      norm_num at hle ⊢
      exact hle
    · exact (Nat.fib_lt_fib (by omega)).2 (by omega)
  have heven_sum := sum_even_fib m n hm hmnle
  have hodd_sum := sum_odd_fib m n hmnle
  constructor
  · intro r hrpos hr
    have hlo : LT.lt (Nat.fib (2 * n + 1))
        (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k + 1)) := by
      rw [hodd_sum]
      have hrec := Nat.fib_add_two (n := 2 * n)
      have hsmall : LT.lt (Nat.fib (2 * m)) (Nat.fib (2 * n)) :=
        (Nat.fib_lt_fib hm2).2 (by omega)
      have hle : Nat.fib (2 * m) ≤ Nat.fib (2 * n + 2) :=
        Nat.fib_mono (by omega)
      omega
    have hhi : LT.lt (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k + 1))
        (Nat.fib (2 * n + 2)) := by
      rw [hodd_sum]
      have hpos : LT.lt 0 (Nat.fib (2 * m)) := Nat.fib_pos.2 (by omega)
      have hle : Nat.fib (2 * m) ≤ Nat.fib (2 * n + 2) :=
        Nat.fib_mono (by omega)
      omega
    rw [hr] at hlo hhi
    have hrlo : LT.lt (2 * n + 1) r := (Nat.fib_lt_fib (by omega)).1 hlo
    have hrhi : LT.lt r (2 * n + 2) := (Nat.fib_lt_fib (by omega)).1 hhi
    omega
  · intro r hrpos hr
    have hlo : LT.lt (Nat.fib (2 * n))
        (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k)) := by
      rw [heven_sum]
      have hrec := Nat.fib_add_two (n := 2 * n - 1)
      have hidx : 2 * n - 1 + 2 = 2 * n + 1 := by omega
      have hidx2 : 2 * n - 1 + 1 = 2 * n := by omega
      rw [hidx, hidx2] at hrec
      have hle : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * n + 1) :=
        Nat.fib_mono (by omega)
      omega
    have hhi : LT.lt (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k))
        (Nat.fib (2 * n + 1)) := by
      rw [heven_sum]
      have hpos : LT.lt 0 (Nat.fib (2 * m - 1)) := Nat.fib_pos.2 (by omega)
      have hle : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * n + 1) :=
        Nat.fib_mono (by omega)
      omega
    rw [hr] at hlo hhi
    have hrlo : LT.lt (2 * n) r := (Nat.fib_lt_fib (by omega)).1 hlo
    have hrhi : LT.lt r (2 * n + 1) := (Nat.fib_lt_fib (by omega)).1 hhi
    omega

end Nat
