/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.KasselReutenauerPositivity
import Mathlib.Tactic.NormNum

/-! # Tests for positivity of the Kassel–Reutenauer polynomials -/

open Polynomial

namespace MetaMathlibExt

-- The positive value at n = 1 comes entirely from the constant coefficient.
example : (kasselReutenauerPoly 1).eval 2 = 1 := by
  have hp : kasselReutenauerPoly 1 = 1 := by
    ext k
    have h0 := kasselReutenauerCoeff_eq_one 1 0 (by decide) (by decide) (by decide)
    have hI : Finset.Icc 1 (1 - 1 : ℕ) = ∅ := by decide
    simp only [coeff_kasselReutenauerPoly, h0, hI, Finset.sum_empty, add_zero, Nat.cast_one,
      coeff_one]
  rw [hp, eval_one]

-- Table 2 gives X + 1 at n = 2. Recover it from the two divisor weights and evaluate at 2.
example : (kasselReutenauerPoly 2).eval 2 = 3 := by
  have hp : kasselReutenauerPoly 2 = X + 1 := by
    ext k
    have h0 := kasselReutenauerCoeff_eq_one 2 0 (by decide) (by decide) (by decide)
    have h1 := kasselReutenauerCoeff_eq_one 2 1 (by decide) (by decide) (by decide)
    have hI : Finset.Icc 1 (2 - 1 : ℕ) = {1} := by decide
    simp only [coeff_kasselReutenauerPoly, h0, h1, hI, Finset.sum_singleton, Nat.cast_one,
      one_mul, Chebyshev.C_one, coeff_add, coeff_one, add_comm]
  rw [hp]
  norm_num

example : 0 < (kasselReutenauerPoly 2).eval 2 :=
  kasselReutenauerPoly_eval_pos 2 (by decide) 2 (by decide)

end MetaMathlibExt
