/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegRFibonacciGeneratingFunction
import Mathlib.Tactic.NormNum

/-! # Tests for the generating function of the negative-order Fibonacci polynomials -/

open MetaMathlibExt PowerSeries

variable {A : Type*} [CommRing A] {r : ℕ} (hr : 2 ≤ r) (x : A) (y : Aˣ)

-- At x = 0 and y = 1, only the shift by r remains.
example : (1 - X ^ r) * mk (fun n => negRFibonacci r (0 : A) 1 (n + 1)) = 1 := by
  simpa using negRFibonacci_generatingFunction hr (0 : A) 1

-- The coefficient at degree r + 1 detects the sign of the first term involving x.
example : negRFibonacci r x y (r + 2) = -(x * ↑y⁻¹) := by
  have h := congrArg (coeff (r + 1) (R := A)) (negRFibonacci_generatingFunction hr x y)
  have h₂ : negRFibonacci r x y 2 = 0 := negRFibonacci_succ_of_lt x y (le_refl 1) (by omega)
  simpa [add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one, h₂,
    negRFibonacci_one, add_eq_zero_iff_eq_neg] using h

local notation "V₂" => mk (negRLucas 2 (1 : ℤ) 1)
local notation "D₂" => (1 - (X : PowerSeries ℤ) ^ 2 + X ^ 3)

-- The recurrence gives V₀ = 3, V₁ = 0, V₂ = 2 and V₃ = -3.
-- Multiplication by 1 - X² + X³ gives coefficients 3, 0, -1, 0 in degrees 0 through 3.
example : (coeff 0 (D₂ * V₂), coeff 1 (D₂ * V₂), coeff 2 (D₂ * V₂), coeff 3 (D₂ * V₂)) =
    (3, 0, -1, 0) := by
  have h₁ : negRLucas 2 (1 : ℤ) 1 1 = 0 := negRLucas_succ_of_lt _ _ (by decide)
  have h₂ : negRLucas 2 (1 : ℤ) 1 2 = 2 := by
    norm_num [negRLucas_self (1 : ℤ) 1 (by decide : 1 ≤ 2)]
  have h₃ : negRLucas 2 (1 : ℤ) 1 3 = -3 := by
    rw [negRLucas_succ_of_le (n := 2) _ _ (by decide) le_rfl]
    norm_num [h₁, negRLucas_zero]
  norm_num [add_mul, sub_mul, coeff_X_pow_mul', coeff_mk, negRLucas_zero, h₁, h₂, h₃]

-- Compute the numerator separately, without using the generating-function theorem.
example : (coeff 0 (C (3 : ℤ) - X ^ 2), coeff 1 (C (3 : ℤ) - X ^ 2),
    coeff 2 (C (3 : ℤ) - X ^ 2), coeff 3 (C (3 : ℤ) - X ^ 2)) = (3, 0, -1, 0) := by
  simp only [map_sub, coeff_C, coeff_X_pow]
  norm_num

example : D₂ * V₂ = C (3 : ℤ) - X ^ 2 := by
  simpa using negRLucas_generatingFunction (r := 2) le_rfl (1 : ℤ) 1
