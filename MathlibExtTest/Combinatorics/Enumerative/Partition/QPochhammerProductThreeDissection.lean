/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection

/-! # Regressions for the three-dissection of the product of the first two Euler factors -/

open MetaMathlibExt QPochhammer

private noncomputable def f (q : ℂ) (k : ℕ) : ℂ := qPochhammerInfRaw (q ^ k) (q ^ k)

private noncomputable def dissection (q : ℂ) : ℂ :=
  f q 6 * f q 9 ^ 4 / (f q 3 * f q 18 ^ 2) - q * f q 9 * f q 18 -
    2 * q ^ 2 * f q 3 * f q 18 ^ 4 / (f q 6 * f q 9 ^ 2)

-- Both analytic expressions can be evaluated directly at zero: each Euler factor is 1.
example : f 0 1 * f 0 2 = 1 := by
  norm_num [f, qPochhammerInfRaw_eq_tprod]

example : dissection 0 = 1 := by
  norm_num [dissection, f, qPochhammerInfRaw_eq_tprod]

-- A client also uses the public dissection at a nonzero argument of norm less than one.
example : f (1 / 2) 1 * f (1 / 2) 2 = dissection (1 / 2) := by
  simpa only [dissection, f, pow_one] using
    qPochhammer_three_dissection_product_one_two (1 / 2) (by norm_num)

open Polynomial

-- To test through degree two for positive k, keep the factors with k(j+1) ≤ 2. All omitted
-- factors are 1 modulo X³, so these finite products suffice on each side after clearing fractions.
private noncomputable def lowEuler (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range (2 / k), (1 - X ^ (k * (j + 1)))

private noncomputable def clearedLeft : Polynomial ℤ :=
  lowEuler 1 * lowEuler 2 * (lowEuler 3 * lowEuler 6 * lowEuler 9 ^ 2 * lowEuler 18 ^ 2)

private noncomputable def clearedRight : Polynomial ℤ :=
  lowEuler 6 ^ 2 * lowEuler 9 ^ 6 - X * (lowEuler 3 * lowEuler 6 * lowEuler 9 ^ 3 * lowEuler 18 ^ 3) -
    X ^ 2 * (2 * (lowEuler 3 ^ 2 * lowEuler 18 ^ 6))

-- On the left the surviving factors are (1 - X)(1 - X²)².
example : clearedLeft.coeff 1 = -1 ∧ clearedLeft.coeff 2 = -2 := by
  have h : clearedLeft = (monomial 0 1 + monomial 1 (-1) + monomial 2 (-2) +
      monomial 3 2 + monomial 4 1 + monomial 5 (-1) : Polynomial ℤ) := by
    simp only [← C_mul_X_pow_eq_monomial]
    norm_num [clearedLeft, lowEuler, Finset.prod_range_succ]
    ring
  rw [h]
  simp only [coeff_add, coeff_monomial]
  norm_num

-- On the right only the explicit linear and quadratic correction terms survive beyond degree zero.
example : clearedRight.coeff 1 = -1 ∧ clearedRight.coeff 2 = -2 := by
  have h : clearedRight = (monomial 0 1 + monomial 1 (-1) + monomial 2 (-2) : Polynomial ℤ) := by
    simp only [← C_mul_X_pow_eq_monomial]
    norm_num [clearedRight, lowEuler]
    ring
  rw [h]
  simp only [coeff_add, coeff_monomial]
  norm_num
