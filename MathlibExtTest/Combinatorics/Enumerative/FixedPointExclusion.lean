/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedPointExclusion
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The value of the signed cycle polynomial at one -/

open MetaMathlibExt Polynomial

private noncomputable def selected (n s : ℕ) := by
  classical
  exact Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦
    (∀ i, g i = i → i.val < s) ∧ FirstPointsInDistinctCycles s n g)

-- The cleared identity would read 0 = 0 at X = 1. Differentiate before evaluating:
-- with m+1 free labels, the surviving factor is s-m.
private lemma signed_at_one (s m : ℕ) :
    ∑ g ∈ selected (m + 1 + s) s, (-((s : ℤ) + 1)) ^ cycleQuotientCount g =
      (-1) ^ s * ((s : ℤ) + 1) ^ s * ((s : ℤ) + 1) ^ m * ((s : ℤ) - m) := by
  let F : ℤ[X] := ∑ g ∈ selected (m + 1 + s) s,
    X ^ excedanceCount (m + 1 + s) g * (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount g
  have h := fixedPointsPerm_excedance_cycle_sum_neg_succ (m + 1 + s) s (by omega)
  change (X - 1) * F = _ at h
  rw [Nat.add_sub_cancel] at h
  have hd := congrArg (fun p : ℤ[X] ↦ eval 1 (derivative p)) h
  simp only [derivative_mul, derivative_pow_succ, derivative_add, derivative_sub, derivative_neg,
    derivative_X, derivative_one, derivative_natCast, derivative_pow, mul_zero, add_zero,
    sub_zero, neg_zero, zero_mul, zero_add, one_mul, mul_one, eval_mul, eval_add, eval_sub,
    eval_X, eval_one, eval_C, eval_pow, eval_natCast, eval_neg, sub_self, one_pow] at hd
  simp only [F, eval_finsetSum, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_neg,
    eval_add, eval_one, eval_natCast] at hd
  rw [hd, pow_succ ((s : ℤ) + 1) m]; ring

-- On five labels, with two distinguished points and three free ones, the signs cancel.
example : ∑ g ∈ selected 5 2, (-3 : ℤ) ^ cycleQuotientCount g = 0 := by
  simpa using signed_at_one 2 2

-- With just two free labels the sum is positive, not zero.
example : ∑ g ∈ selected 4 2, (-3 : ℤ) ^ cycleQuotientCount g = 27 := by
  convert signed_at_one 2 1 using 1 <;> norm_num
