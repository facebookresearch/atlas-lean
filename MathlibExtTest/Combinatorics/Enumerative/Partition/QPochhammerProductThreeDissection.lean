/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-! # Regressions for the three-dissection of the product of the first two Euler factors -/

open MetaMathlibExt QPochhammer PowerSeries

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

local notation "E" => qEulerProduct

private theorem pentagonal_small :
    constantCoeff (pentagonalSeries ℤ) = 1 ∧ coeff 1 (pentagonalSeries ℤ) = -1 ∧
      coeff 2 (pentagonalSeries ℤ) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, ← show pentagonal 0 = 0 by norm_num [pentagonal_def],
      coeff_pentagonalSeries_pentagonal]
    norm_num [Int.coe_negOnePow]
  · rw [← show pentagonal 1 = 1 by norm_num [pentagonal_def], coeff_pentagonalSeries_pentagonal]
    norm_num [Int.coe_negOnePow]
  · rw [← show pentagonal (-1) = 2 by norm_num [pentagonal_def], coeff_pentagonalSeries_pentagonal]
    norm_num [Int.coe_negOnePow]

private theorem coeff_two_mul (A B : ℤ⟦X⟧) :
    coeff 2 (A * B) = coeff 0 A * coeff 2 B + coeff 1 A * coeff 1 B +
      coeff 2 A * coeff 0 B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

-- After multiplying by the common denominator, the coefficients of q and q² are -1 and -2.
-- On the left they come from f₁ and f₂; factors with k ≥ 3 only contribute their constant terms.
private noncomputable def clearedLeft : ℤ⟦X⟧ :=
  E 1 * E 2 * (E 3 * E 6 * E 9 ^ 2 * E 18 ^ 2)

private noncomputable def clearedRight : ℤ⟦X⟧ :=
  E 6 ^ 2 * E 9 ^ 6 - X * (E 3 * E 6 * E 9 ^ 3 * E 18 ^ 3) -
    X ^ 2 * (2 * (E 3 ^ 2 * E 18 ^ 6))

example : coeff 1 clearedLeft = -1 ∧ coeff 2 clearedLeft = -2 := by
  constructor <;> norm_num [clearedLeft, pow_succ, coeff_one_mul, coeff_two_mul,
    coeff_zero_eq_constantCoeff, qEulerProduct_eq_expand, coeff_expand,
    pentagonal_small.1, pentagonal_small.2.1, pentagonal_small.2.2]

-- On the right the linear and quadratic correction terms give the two coefficients separately.
example : coeff 1 clearedRight = -1 ∧ coeff 2 clearedRight = -2 := by
  constructor <;> norm_num [clearedRight, pow_succ, coeff_one_mul, coeff_two_mul,
    coeff_zero_eq_constantCoeff, qEulerProduct_eq_expand, coeff_expand,
    pentagonal_small.1, pentagonal_small.2.1, pentagonal_small.2.2]
