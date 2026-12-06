/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Conv

/-!
# Uniqueness of Drazin inverses

In a monoid (in particular a ring), a Drazin inverse of `A` of index at most `k` (an element `X` commuting with `A` with
`X A X = X` and `A ^ (k + 1) X = A ^ k`) is unique: any two such `X`, `Y` are equal.

## Main results

* `eq_of_isDrazinInverse`
-/

@[expose] public section

/-- If `X` and `Y` both satisfy `A ^ (k + 1) * _ = A ^ k`, `_ * A * _ = _` and commute with `A`,
then `X = Y`. -/
theorem eq_of_isDrazinInverse {R : Type*} [Monoid R] (A X Y : R) (k : ℕ)
    (hX1 : A ^ (k + 1) * X = A ^ k)
    (hX2 : X * A * X = X)
    (hX3 : A * X = X * A)
    (hY1 : A ^ (k + 1) * Y = A ^ k)
    (hY2 : Y * A * Y = Y)
    (hY3 : A * Y = Y * A) :
    X = Y := by
  have hcAX : Commute A X := hX3
  have hcAY : Commute A Y := hY3
  have hA_mul_pow : ∀ n : ℕ, A * A ^ n = A ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc A * A ^ (n + 1) = A * (A ^ n * A) := by rw [pow_succ]
        _ = A * A ^ n * A := by rw [← mul_assoc]
        _ = A ^ (n + 1) * A := by rw [ih]
        _ = A ^ (n + 2) := by rw [← pow_succ]
  have hXeq : X = X ^ 2 * A := by
    calc X = X * A * X := hX2.symm
      _ = X * (A * X) := by rw [mul_assoc]
      _ = X * (X * A) := by rw [hX3]
      _ = X * X * A := by rw [← mul_assoc]
      _ = X ^ 2 * A := by rw [← sq]
  have hYeq : Y = Y ^ 2 * A := by
    calc Y = Y * A * Y := hY2.symm
      _ = Y * (A * Y) := by rw [mul_assoc]
      _ = Y * (Y * A) := by rw [hY3]
      _ = Y * Y * A := by rw [← mul_assoc]
      _ = Y ^ 2 * A := by rw [← sq]
  have hX_pow : ∀ n : ℕ, X = X ^ (n + 1) * A ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hX_step : X ^ (n + 1) = X ^ (n + 2) * A := by
        calc X ^ (n + 1) = X ^ n * X := by rw [pow_succ]
          _ = X ^ n * (X ^ 2 * A) := by rw [← hXeq]
          _ = X ^ n * X ^ 2 * A := by rw [← mul_assoc]
          _ = X ^ (n + 2) * A := by rw [← pow_add X n 2]
      calc X = X ^ (n + 1) * A ^ n := ih
        _ = X ^ (n + 2) * A * A ^ n := by rw [hX_step]
        _ = X ^ (n + 2) * (A * A ^ n) := by rw [mul_assoc]
        _ = X ^ (n + 2) * A ^ (n + 1) := by rw [hA_mul_pow]
  have hY_pow : ∀ n : ℕ, Y = Y ^ (n + 1) * A ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hY_step : Y ^ (n + 1) = Y ^ (n + 2) * A := by
        calc Y ^ (n + 1) = Y ^ n * Y := by rw [pow_succ]
          _ = Y ^ n * (Y ^ 2 * A) := by rw [← hYeq]
          _ = Y ^ n * Y ^ 2 * A := by rw [← mul_assoc]
          _ = Y ^ (n + 2) * A := by rw [← pow_add Y n 2]
      calc Y = Y ^ (n + 1) * A ^ n := ih
        _ = Y ^ (n + 2) * A * A ^ n := by rw [hY_step]
        _ = Y ^ (n + 2) * (A * A ^ n) := by rw [mul_assoc]
        _ = Y ^ (n + 2) * A ^ (n + 1) := by rw [hA_mul_pow]
  have hAX_idem : A * X * (A * X) = A * X := by
    calc A * X * (A * X) = A * (X * (A * X)) := by rw [mul_assoc]
      _ = A * (X * A * X) := by rw [← mul_assoc X A X]
      _ = A * X := by rw [hX2]
  have hAX_pow : ∀ n : ℕ, (A * X) ^ (n + 1) = A * X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (A * X) ^ (n + 2) = (A * X) ^ (n + 1) * (A * X) := by rw [pow_succ]
        _ = A * X * (A * X) := by rw [ih]
        _ = A * X := hAX_idem
  have hcomm_pow : X ^ (k + 1) * A ^ (k + 1) = (A * X) ^ (k + 1) := by
    have h1 : X ^ (k + 1) * A ^ (k + 1) = A ^ (k + 1) * X ^ (k + 1) :=
      (hcAX.symm.pow_pow (k + 1) (k + 1)).eq
    rw [h1, ← hcAX.mul_pow]
  have hXAY : X = A * X * Y := by
    calc X = X ^ (k + 1) * A ^ k := hX_pow k
      _ = X ^ (k + 1) * (A ^ (k + 1) * Y) := by rw [← hY1]
      _ = X ^ (k + 1) * A ^ (k + 1) * Y := by rw [← mul_assoc]
      _ = (A * X) ^ (k + 1) * Y := by rw [hcomm_pow]
      _ = A * X * Y := by rw [hAX_pow k]
  have hX_iter : ∀ n : ℕ, X = A ^ n * X * Y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc X = A * X * Y := hXAY
        _ = A * (A ^ n * X * Y ^ n) * Y := by conv_lhs => rw [ih]
        _ = A * A ^ n * X * Y ^ n * Y := by simp only [← mul_assoc]
        _ = A ^ (n + 1) * X * Y ^ n * Y := by rw [hA_mul_pow]
        _ = A ^ (n + 1) * X * (Y ^ n * Y) := by rw [mul_assoc (A ^ (n + 1) * X)]
        _ = A ^ (n + 1) * X * Y ^ (n + 1) := by rw [← pow_succ]
  have hX_final : X = A ^ k * Y ^ (k + 1) := by
    have h := hX_iter (k + 1)
    calc X = A ^ (k + 1) * X * Y ^ (k + 1) := h
      _ = A ^ k * Y ^ (k + 1) := by rw [hX1]
  have hY_final : Y = A ^ k * Y ^ (k + 1) := by
    calc Y = Y ^ (k + 1) * A ^ k := hY_pow k
      _ = A ^ k * Y ^ (k + 1) := (hcAY.symm.pow_pow (k + 1) k).eq
  exact hX_final.trans hY_final.symm
