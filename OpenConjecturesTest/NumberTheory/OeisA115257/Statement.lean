/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Coeff
import OpenConjectures.NumberTheory.OeisA115257.Statement

open OpenConjectures.NumberTheory.OeisA115257



example : a 0 = 1 := by decide
example : a 2 = 41 := by decide

example : (polyP 1).eval 1 = 5 := by norm_num [polyP, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
example : (polyQ 1).eval 1 = 3 := by norm_num [polyQ, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
example (h : centralBinomialPIrreducible) : Irreducible (polyP 1) := h 1 (by decide)
example (h : centralBinomialQIrreducible) : Irreducible (polyQ 1) := h 1 (by decide)


example : (polyP 2).eval 1 = 41 := by
  norm_num [polyP, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
example : (polyQ 2).eval 1 = 15 := by
  norm_num [polyQ, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]


example : (polyP 2).coeff 0 = 1 := by
  norm_num [polyP, Finset.sum_range_succ, Nat.centralBinom, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : (polyP 2).coeff 2 = 36 := by
  norm_num [polyP, Finset.sum_range_succ, Nat.centralBinom, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : (polyQ 2).coeff 0 = 1 := by
  norm_num [polyQ, Finset.sum_range_succ, Nat.centralBinom, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : (polyQ 2).coeff 2 = 12 := by
  norm_num [polyQ, Finset.sum_range_succ, Nat.centralBinom, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : ¬ Irreducible (polyP 0) := by simp [polyP, Nat.centralBinom]
example : ¬ Irreducible (polyQ 0) := by simp [polyQ, Nat.centralBinom]
example : centralBinomialPIrreducible ↔
    ∀ n : ℕ, 1 ≤ n → Irreducible (polyP n) := Iff.rfl
example : centralBinomialQIrreducible ↔
    ∀ n : ℕ, 1 ≤ n → Irreducible (polyQ n) := Iff.rfl
