/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfSquaresRepCountIntegerRoot

/-!
# Tests for integer zeros of the square and triangular counting polynomials
-/

namespace MathlibExtTest.NumberTheory.SquaresTriangularRepresentationsSumOfSquaresRepCountIntegerRoot

open MetaMathlibExt

-- The counting polynomial for `n = 1` vanishes at `0` and takes value `2` at `1`.
example : ∃ P : Polynomial ℤ, P.eval 0 = 0 ∧ P.eval 1 = 2 := by
  obtain ⟨P, hP, -⟩ := sumOfSquaresRepCount_integer_root 1
  have hr0 : sumOfSquaresRepCount 0 1 = 0 := by
    rw [sumOfSquaresRepCount_eq_coeff_of_unit isUnit_squareThetaSeries.unit (IsUnit.unit_spec _)]
    simp [PowerSeries.coeff_one]
  refine ⟨P, ?_, ?_⟩
  · simpa [hr0] using hP 0
  · have h1 := hP 1
    rw [sumOfSquaresRepCount_one, coeff_squareThetaSeries_small.2.1] at h1
    simpa using h1

-- Every nonzero integer zero of `r_·(1)` divides a fixed integer.
example : ∃ c : ℤ, ∀ k : ℤ, k ≠ 0 → sumOfSquaresRepCount k 1 = 0 → k ∣ c := by
  obtain ⟨P, -, hP⟩ := sumOfSquaresRepCount_integer_root 1
  exact ⟨P.coeff 1, fun k hk h0 => (hP k hk h0).1⟩

-- No pair of squares sums to 3: the coefficients of degrees 2 and 3 both vanish.
private theorem squares_two_three : sumOfSquaresRepCount 2 3 = 0 := by
  rw [sumOfSquaresRepCount_eq_coeff_of_unit isUnit_squareThetaSeries.unit (IsUnit.unit_spec _),
    zpow_ofNat, Units.val_pow_eq_pow_val, IsUnit.unit_spec, sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hc3 : PowerSeries.coeff 3 squareThetaSeries = 0 := by
    rw [coeff_squareThetaSeries]
    decide
  simp [Finset.sum_range_succ, coeff_squareThetaSeries_small.2.2.1, hc3]

-- The nonzero root `2` divides the linear coefficient and satisfies the strict bound.
example : ∃ P : Polynomial ℤ, (2 : ℤ) ∣ P.coeff 1 ∧
    ∃ i < 3, (2 : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - i)) := by
  obtain ⟨P, -, hP⟩ := sumOfSquaresRepCount_integer_root 3
  obtain ⟨hdvd, i, hi, hlt⟩ := hP 2 (by norm_num) squares_two_three
  exact ⟨P, hdvd, i, hi, by simpa using hlt⟩

-- 2 is not triangular; the only ordered pair of triangular numbers summing to 2 is (1, 1).
private theorem triangular_one_two : sumOfTriangularRepCount 1 2 = 0 := by
  rw [sumOfTriangularRepCount_eq_coeff_of_unit isUnit_triangularThetaSeries.unit
    (IsUnit.unit_spec _), zpow_one, IsUnit.unit_spec, coeff_triangularThetaSeries_small.2.2.1]

private theorem triangular_two_two : sumOfTriangularRepCount 2 2 = 1 := by
  rw [sumOfTriangularRepCount_eq_coeff_of_unit isUnit_triangularThetaSeries.unit
    (IsUnit.unit_spec _), zpow_ofNat, Units.val_pow_eq_pow_val, IsUnit.unit_spec, sq,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, coeff_triangularThetaSeries_small.1,
    coeff_triangularThetaSeries_small.2.1, coeff_triangularThetaSeries_small.2.2.1]

-- At degree 2 the scaled counting polynomial is `X * (X - 1)`. Check its evaluations
-- against the independently computed counts and verify the two root conditions directly.
example :
    let P : Polynomial ℤ := Polynomial.X * (Polynomial.X - 1)
    P.eval 1 = (Nat.factorial 2 : ℤ) * sumOfTriangularRepCount 1 2 ∧
      P.eval 2 = (Nat.factorial 2 : ℤ) * sumOfTriangularRepCount 2 2 ∧
      P.coeff 1 = -1 ∧ (1 : ℤ) ∣ P.coeff 1 ∧
      ∃ i < 2, (1 : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - i)) := by
  let P : Polynomial ℤ := Polynomial.X * (Polynomial.X - 1)
  have hc : P.coeff 1 = -1 := by
    simp [P, mul_sub, ← pow_two, Polynomial.coeff_X_pow]
  refine ⟨?_, ?_, hc, one_dvd _, 1, by decide, ?_⟩
  · norm_num [P, triangular_one_two]
  · norm_num [P, triangular_two_two]
  · rw [hc]
    norm_num [Real.rpow_one]

-- The public theorem gives a witness with these evaluations and the same two root conditions.
example : ∃ P : Polynomial ℤ, P.eval 1 = 0 ∧ P.eval 2 = 2 ∧ (1 : ℤ) ∣ P.coeff 1 ∧
    ∃ i < 2, (1 : ℝ) < 2 * (|P.coeff i| : ℝ) ^ ((1 : ℝ) / ((2 : ℝ) - i)) := by
  obtain ⟨P, hP, hroot⟩ := sumOfTriangularRepCount_integer_root 2
  obtain ⟨hdvd, i, hi, hlt⟩ := hroot 1 one_ne_zero triangular_one_two
  refine ⟨P, ?_, ?_, hdvd, i, hi, by simpa using hlt⟩
  · simpa [triangular_one_two] using hP 1
  · simpa [triangular_two_two] using hP 2

end MathlibExtTest.NumberTheory.SquaresTriangularRepresentationsSumOfSquaresRepCountIntegerRoot
