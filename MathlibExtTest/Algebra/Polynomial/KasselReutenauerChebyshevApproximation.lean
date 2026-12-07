/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.KasselReutenauerChebyshevApproximation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the Chebyshev approximation to the Kassel–Reutenauer polynomials -/

open Polynomial

namespace MetaMathlibExt

-- At n = 2 the constant coefficient is exactly at the cutoff. Both polynomials are X + 1.
example : (kasselReutenauerPoly 2 - chebyshevCPartialSum 1).coeff 0 = 0 := by
  have h0 := kasselReutenauerCoeff_eq_one 2 0 (by decide) (by decide) (by decide)
  have h1 := kasselReutenauerCoeff_eq_one 2 1 (by decide) (by decide) (by decide)
  have hI : Finset.Icc 1 (2 - 1 : ℕ) = {1} := by decide
  rw [coeff_sub, coeff_kasselReutenauerPoly, coeff_chebyshevCPartialSum, h0, hI]
  simp [h1]

-- For n = 3, Tables 2 and 4 give a difference of -1, so all positive-degree coefficients vanish.
private theorem coeff_succ_difference_three (k : ℕ) :
    (kasselReutenauerPoly 3 - chebyshevCPartialSum 2).coeff k.succ = 0 := by
  simp only [coeff_sub, coeff_kasselReutenauerPoly, coeff_chebyshevCPartialSum,
    Nat.succ_ne_zero, ite_false, zero_add, sub_eq_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hib := Finset.mem_Icc.mp hi
  rw [kasselReutenauerCoeff_eq_one 3 i (by decide) (by omega) hib.2, Nat.cast_one, one_mul]

-- The constant coefficient is nonzero: otherwise the two polynomials would coincide at n = 3.
private theorem coeff_zero_difference_three_ne_zero :
    (kasselReutenauerPoly 3 - chebyshevCPartialSum 2).coeff 0 ≠ 0 := by
  intro hz
  have heq : kasselReutenauerPoly 3 = chebyshevCPartialSum 2 := by
    ext k
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    cases k with
    | zero => exact hz
    | succ k => exact coeff_succ_difference_three k
  obtain ⟨m, hm⟩ := (kasselReutenauerPoly_eq_chebyshevCPartialSum_iff 3 (by decide)).mp heq
  cases m with
  | zero => norm_num at hm
  | succ m =>
    rw [pow_succ] at hm
    omega

-- The API applies to the surviving constant coefficient at n = 3.
example : 2 * 0 + 2 < (3 : ℕ) :=
  kasselReutenauerPoly_sub_chebyshevCPartialSum_coeff 3 (by decide) 0
    coeff_zero_difference_three_ne_zero

-- Compute the six coefficients at the first allowed index from the divisor weights and the
-- Chebyshev recurrence. The expected values are those of Corollary 13 at n = 10.
example (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 9) :
    (kasselReutenauerPoly 10).coeff k =
      (X ^ 9 + X ^ 8 - 8 * X ^ 7 - 7 * X ^ 6 + 21 * X ^ 5 + 15 * X ^ 4 : ℤ[X]).coeff k := by
  simp only [coeff_kasselReutenauerPoly, show k ≠ 0 by omega, ite_false, zero_add]
  have hI : Finset.Icc 1 (10 - 1 : ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hI]
  have c3 : Chebyshev.C ℤ 3 = X ^ 3 - 3 * X := by
    rw [Chebyshev.C_eq ℤ 3]
    norm_num [Chebyshev.C_two, Chebyshev.C_one]
    ring
  have c4 : Chebyshev.C ℤ 4 = X ^ 4 - 4 * X ^ 2 + 2 := by
    rw [Chebyshev.C_eq ℤ 4]
    norm_num [c3, Chebyshev.C_two]
    ring
  have c5 : Chebyshev.C ℤ 5 = X ^ 5 - 5 * X ^ 3 + 5 * X := by
    rw [Chebyshev.C_eq ℤ 5]
    norm_num [c4, c3]
    ring
  have c6 : Chebyshev.C ℤ 6 = X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 2 := by
    rw [Chebyshev.C_eq ℤ 6]
    norm_num [c5, c4]
    ring
  have c7 : Chebyshev.C ℤ 7 = X ^ 7 - 7 * X ^ 5 + 14 * X ^ 3 - 7 * X := by
    rw [Chebyshev.C_eq ℤ 7]
    norm_num [c6, c5]
    ring
  have c8 : Chebyshev.C ℤ 8 = X ^ 8 - 8 * X ^ 6 + 20 * X ^ 4 - 16 * X ^ 2 + 2 := by
    rw [Chebyshev.C_eq ℤ 8]
    norm_num [c7, c6]
    ring
  have c9 : Chebyshev.C ℤ 9 = X ^ 9 - 9 * X ^ 7 + 27 * X ^ 5 - 30 * X ^ 3 + 9 * X := by
    rw [Chebyshev.C_eq ℤ 9]
    norm_num [c8, c7]
    ring
  have hw (i : ℕ) (hi : 4 ≤ i) (hi' : i ≤ 9) : kasselReutenauerCoeff 10 i = 1 :=
    kasselReutenauerCoeff_eq_one 10 i (by decide) (by omega) (by simpa using hi')
  interval_cases k <;>
    norm_num [Finset.sum_insert, Chebyshev.C_one, Chebyshev.C_two, c3, c4, c5, c6, c7, c8, c9,
      coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_natCast_mul, coeff_natCast_ite,
      hw 4 (by decide) (by decide), hw 5 (by decide) (by decide), hw 6 (by decide) (by decide),
      hw 7 (by decide) (by decide), hw 8 (by decide) (by decide), hw 9 (by decide) (by decide)]

example :
    (kasselReutenauerPoly 10 -
      (X ^ 9 + X ^ 8 - 8 * X ^ 7 - 7 * X ^ 6 + 21 * X ^ 5 + 15 * X ^ 4)).degree < 4 := by
  simpa [Nat.choose] using kasselReutenauerPoly_top_coeffs 10 (by decide)

end MetaMathlibExt
