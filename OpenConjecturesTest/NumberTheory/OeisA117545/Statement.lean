/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.Prime
import OpenConjectures.NumberTheory.OeisA117545.Statement

open OpenConjectures.NumberTheory.OeisA117545


example : ¬ (Polynomial.eval (0 : ℤ) (Polynomial.cyclotomic 2 ℤ)).natAbs.Prime := by norm_num [Polynomial.cyclotomic_two]
example (h : cyclotomicPrimeValueExists) : ∃ k > 0, (Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs.Prime := h 1 (by decide)


example : a 1 = 2 := by
  apply IsLeast.csInf_eq
  constructor
  · norm_num [Polynomial.cyclotomic_two]
  · intro k hk
    by_contra! hlt
    interval_cases k <;> norm_num [Polynomial.cyclotomic_one] at hk


-- The excluded argument has no prime value at any positive cyclotomic index.
example (k : ℕ) (hk : 0 < k) :
    ¬ (Polynomial.eval (0 : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs.Prime := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h | h
  · subst k
    norm_num [Polynomial.cyclotomic_one]
  · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero ℤ h]
    decide
example : cyclotomicPrimeValueExists ↔
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧
      (Polynomial.eval (n : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs.Prime := Iff.rfl
