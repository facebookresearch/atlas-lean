/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.KasselReutenauerChebyshevApproximation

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

end MetaMathlibExt
