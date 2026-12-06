/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RingTheory.Polynomial.Resultant.PaddedDegree

open Polynomial

-- The constant factor is padded from degree zero to degree one.
example : (C (2 : ℚ)).natDegree < 1 := by simp

example : resultant (X : ℚ[X]) (C 2 * (X + C 3)) 1 (1 + 1) = 6 := by
  rw [resultant_mul_right_of_natDegree_le _ _ _ _ _ _ (by simp) (by simp) (natDegree_X_add_C _).le]
  rw [resultant_C_right, resultant_X_add_C_right (X : ℚ[X]) 1 3 (by simp)]
  norm_num

example : resultant (C 2 * (X + C 3)) (X : ℚ[X]) (1 + 1) 1 = 6 := by
  rw [resultant_mul_left_of_natDegree_le _ _ _ _ _ _ (by simp) (natDegree_X_add_C _).le (by simp)]
  rw [resultant_C_left, resultant_X_add_C_left (X : ℚ[X]) 1 3 (by simp)]
  norm_num

-- Here the strictly padded resultant is 4, whereas the exact-degree resultant is 2.
example : IsCoprime (X : ℚ[X]) (C 2) := by
  have h : resultant (X : ℚ[X]) (C 2) 2 0 = 4 := by norm_num
  exact isCoprime_of_resultant_ne_zero _ _ 2 0 (by simp) (by simp) (by simp) (by rw [h]; norm_num)

example : resultant (X : ℚ[X]) X 1 1 = 0 ∧ ¬ IsCoprime (X : ℚ[X]) X := by
  have h : resultant (X : ℚ[X]) X = 0 := resultant_self_eq_zero _ (by simp)
  exact ⟨by simpa using h, (resultant_eq_zero_iff.mp h).2⟩

-- The zero-size resultant is 1 even for two zero polynomials.
example : resultant (0 : ℚ[X]) 0 0 0 ≠ 0 ∧ ¬ IsCoprime (0 : ℚ[X]) 0 := by
  exact ⟨by simp, not_isCoprime_zero_zero⟩
