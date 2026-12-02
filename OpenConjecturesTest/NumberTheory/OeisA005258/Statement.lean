/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Coeff
import OpenConjectures.NumberTheory.OeisA005258.Statement

open OpenConjectures.NumberTheory.OeisA005258



example : a 0 = 1 := by decide
example : a 2 = 19 := by decide

example : (aperyPoly 0).eval 1 = 1 := by norm_num [aperyPoly]
example : (aperyPoly 1).eval 1 = 3 := by norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose]
example (h : aperyPolynomialsIrreducible) : Irreducible (aperyPoly 1) := h 1 (by decide)


example : (aperyPoly 2).eval 1 = 19 := by
  norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose]


-- Coefficient positions distinguish this family from multiplication by X.
example : (aperyPoly 2).coeff 0 = 1 := by
  norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : (aperyPoly 2).coeff 1 = 12 := by
  norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : (aperyPoly 2).coeff 2 = 6 := by
  norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
example : aperyPoly 0 = 1 := by simp [aperyPoly]
example : ¬ Irreducible (aperyPoly 0) := by simp [aperyPoly]
-- Source domain equivalence, paired with the excluded unit above.
example : aperyPolynomialsIrreducible ↔
    ∀ n : ℕ, 1 ≤ n → Irreducible (aperyPoly n) := Iff.rfl
