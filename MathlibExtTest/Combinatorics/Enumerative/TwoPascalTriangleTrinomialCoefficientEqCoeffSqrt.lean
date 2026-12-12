/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoPascalTriangleTrinomialCoefficientEqCoeffSqrt
import Mathlib.Tactic.NormNum

/-!
# Tests for trinomial coefficients from a square-root series

The examples extract nonzero interior coefficients when `2 * a = b` and `2 * a < b`,
a zero coefficient outside the trinomial row, and a nontrivial central coefficient for `k = 0`.
Each series satisfies `S ^ 2 = 1 - 2 * X - 3 * X ^ 2` and `constantCoeff S = 1`.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 38.
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.html>
-/

namespace MathlibExtTest.Combinatorics.Enumerative.TwoPascalTriangleTrinomialCoefficientEqCoeffSqrt

open MetaMathlibExt PowerSeries

example (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) : coeff 3 (S⁻¹ * (1 - X - S)) = 4 := by
  have h23 : trinomialCoefficient 2 3 = 2 := by
    norm_num [trinomialCoefficient, pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Polynomial.coeff_one, Polynomial.coeff_X]
  have h := trinomialCoefficient_eq_coeff_sqrt 1 1 2 1 (by decide) S hS hS0
  norm_num [h23] at h
  exact h.symm

example (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) : coeff 5 (S⁻¹ * (1 - X - S) ^ 2) = 12 := by
  have h35 : trinomialCoefficient 3 5 = 3 := by
    norm_num [trinomialCoefficient, pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Polynomial.coeff_one, Polynomial.coeff_X]
  have h := trinomialCoefficient_eq_coeff_sqrt 2 1 3 1 (by decide) S hS hS0
  norm_num [h35] at h
  exact h.symm

example (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) : coeff 3 (S⁻¹ * (1 - X - S) ^ 2) = 0 := by
  have h := trinomialCoefficient_eq_coeff_sqrt 1 0 1 2 (by decide) S hS hS0
  simpa [trinomialCoefficient_zero_of_bound 1 3 (by decide)] using h.symm

example (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hS0 : constantCoeff S = 1) : coeff 2 S⁻¹ = 3 := by
  have h22 : trinomialCoefficient 2 2 = 3 := by
    norm_num [trinomialCoefficient, pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Polynomial.coeff_one, Polynomial.coeff_X]
  have h := trinomialCoefficient_eq_coeff_sqrt 2 1 2 0 (by decide) S hS hS0
  norm_num [h22] at h
  exact h.symm

end MathlibExtTest.Combinatorics.Enumerative.TwoPascalTriangleTrinomialCoefficientEqCoeffSqrt
