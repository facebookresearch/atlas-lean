/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialLogConcavity
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm

open MetaMathlibExt Polynomial

-- The all-indices API covers an empty row, the truncated predecessor, and the upper boundary.
example : (minusculePolynomialA 0).coeff 1 * (minusculePolynomialA 0).coeff 3 ≤
    (minusculePolynomialA 0).coeff 2 ^ 2 :=
  minusculePolynomialA_coeff_logConcave 0 2

example : (minusculePolynomialA 2).coeff 0 * (minusculePolynomialA 2).coeff 1 ≤
    (minusculePolynomialA 2).coeff 0 ^ 2 :=
  minusculePolynomialA_coeff_logConcave 2 0

example : (minusculePolynomialA 4).coeff 3 * (minusculePolynomialA 4).coeff 5 ≤
    (minusculePolynomialA 4).coeff 4 ^ 2 :=
  minusculePolynomialA_coeff_logConcave 4 4

-- Four terms are enough to check the published cubic difference. Obtain `N₄` from
-- Proposition 9, rather than unfolding the definition or using either log-concavity theorem.
private theorem minuscule_four :
    minusculePolynomialA 4 = C 20 * X + C 56 * X ^ 2 + C 20 * X ^ 3 := by
  apply expand_injective (R := ℚ) (n := 2) (by decide)
  simp only [expand_eq_comp_X_pow]
  apply mul_left_cancel₀ (a := C (16 : ℚ) * X) (by simp)
  rw [minusculePolynomialA_comp_sq]
  simp only [add_comp, mul_comp, pow_comp, X_comp, map_ofNat]
  norm_num [map_ofNat]
  ring

-- The first row with three nonzero coefficients has a strict interior inequality.
example : (minusculePolynomialA 4).coeff 1 * (minusculePolynomialA 4).coeff 3 <
    (minusculePolynomialA 4).coeff 2 ^ 2 := by
  norm_num [minuscule_four, coeff_C_mul_X, coeff_C_mul_X_pow]

-- The first nonzero difference consists of a single quadratic term.
example : minusculePolynomialA 2 ^ 2 - minusculePolynomialA 3 * minusculePolynomialA 1 =
    C 4 * X ^ 2 := by
  rw [minusculePolynomialA_one, minusculePolynomialA_two]
  simp only [mul_zero, sub_zero, map_ofNat]
  ring

-- At index three, both endpoints and the odd interior coefficient are nonzero (Section 4).
example : minusculePolynomialA 3 ^ 2 - minusculePolynomialA 4 * minusculePolynomialA 2 =
    C 24 * X ^ 2 + C 16 * X ^ 3 + C 24 * X ^ 4 := by
  rw [minusculePolynomialA_two, minusculePolynomialA_three, minuscule_four]
  simp only [map_ofNat]
  ring

example : 0 ≤ (minusculePolynomialA 3 ^ 2 -
    minusculePolynomialA 4 * minusculePolynomialA 2).coeff 3 :=
  minusculePolynomialA_x_logConcave 3 3
