/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.BinaryMonomialWaring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BinaryMonomialWaringTest
open MvPolynomial

private abbrev P := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev x := (X 0 : P)
private noncomputable abbrev y := (X 1 : P)
private abbrev rep (a b r : ℕ) := ∃ u v : Fin r → ℂ,
  x ^ a * y ^ b = ∑ i, (C (u i) * x + C (v i) * y) ^ (a + b)

-- A highly unbalanced monomial needs five powers, not min(4,1)+1 = 2.
-- This also exercises the case where the larger exponent is on the first variable.
example : rep 4 1 5 ∧ ¬ rep 4 1 4 := by
  have h := isLeast_waring_binary_monomial 4 1 (by decide) (by decide)
  refine ⟨h.1, fun e ↦ ?_⟩
  have impossible : 5 ≤ 4 := h.2 e
  omega

-- xy has a decomposition into two literal squares, not just two weighted squares.
example : x * y = (C (1 / 2 : ℂ) * (x + y)) ^ 2 +
    (C (Complex.I / 2) * (x - y)) ^ 2 := by
  have h : (C (Complex.I / 2) : P) ^ 2 = -C (1 / 2 : ℂ) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_neg]; congr 1
    rw [div_pow, Complex.I_sq]; norm_num
  rw [mul_pow, mul_pow, h]
  have hc : (C (1 / 2 : ℂ) : P) ^ 2 * 4 = 1 := by
    have four : (C (4 : ℂ) : P) = 4 := map_ofNat C 4
    rw [← four, ← map_pow, ← map_mul]; norm_num
  linear_combination -x * y * hc

-- The positive-exponent hypothesis matters: y^4 is already one fourth power.
example : rep 0 4 1 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩; simp

end BinaryMonomialWaringTest
