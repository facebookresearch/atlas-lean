/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.NumberTheory.Recurrences.JacobsthalOffsetIntegral
import MathlibExt.NumberTheory.Recurrences.KJacobsthalBinet

open MetaMathlibExt

local notation "J₂" => (lucasU (kJacobsthalParams 1) 2 : ℝ)
local notation "j₂" => (lucasV (kJacobsthalParams 1) 2 : ℝ)

private theorem j_one : (lucasV (kJacobsthalParams 1) 1 : ℝ) = 1 := by
  have h := (kJacobsthal_binet_identities 1 1).1
  norm_num [lucasU_one] at h
  linarith

-- With n = 0 and ℓ = r = 1, the reciprocal has a removable singularity at -1/3.
example : (∫ x in (-1 : ℝ)..1, (1 + 3 * x) * (1 + 3 * x)⁻¹) = 2 := by
  have h := jacobsthal_mul_add_eq_integral 1 0 1
  norm_num [lucasU_one, j_one, zpow_neg_one] at h
  linarith

-- For ℓ = n = 2 and r = 1 the endpoints recover J₅ = 11.
example : (∫ x in (-1 : ℝ)..1, (7 + 9 * x) * (5 + 3 * x)) = 88 := by
  obtain ⟨hp, hm, _⟩ := kJacobsthal_binet_identities 1 5
  norm_num at hp hm
  have hJ : (lucasU (kJacobsthalParams 1) 5 : ℝ) = 11 := by linarith
  have h := jacobsthal_mul_add_eq_integral 2 2 1
  norm_num [lucasU_one, lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two, hJ, j_one,
    zpow_one] at h
  linarith

-- At ℓ = 2 and n = 3, (5 + 3x)² integrates to 56 on [-1, 1].
private theorem multiples_integral_value :
    (3 : ℝ) * J₂ / 2 ^ (3 : ℕ) * ∫ x in (-1 : ℝ)..1, (j₂ + 3 * J₂ * x) ^ ((3 : ℤ) - 1) = 21 := by
  have h : (∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ (2 : ℕ)) = 56 := by
    rw [intervalIntegral.integral_comp_add_mul (fun y : ℝ => y ^ (2 : ℕ))
      (by norm_num : (3 : ℝ) ≠ 0) 5, integral_pow]
    norm_num
  norm_num [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two, zpow_natCast, h]

-- Independently check J₆ = 21 by the Binet equations and compare with the integral.
example : (lucasU (kJacobsthalParams 1) (2 * 3) : ℝ) =
    (3 : ℝ) * J₂ / 2 ^ (3 : ℕ) * ∫ x in (-1 : ℝ)..1, (j₂ + 3 * J₂ * x) ^ ((3 : ℤ) - 1) := by
  rw [multiples_integral_value]
  obtain ⟨hp, hm, _⟩ := kJacobsthal_binet_identities 1 6
  norm_num at hp hm
  linarith

-- At n = 0 the prefactor vanishes, even when the reciprocal has a pole.
example : (lucasU (kJacobsthalParams 1) (1 * 0) : ℝ) =
    (0 : ℝ) * (lucasU (kJacobsthalParams 1) 1 : ℝ) / 2 ^ (0 : ℕ) *
      ∫ x in (-1 : ℝ)..1,
        ((lucasV (kJacobsthalParams 1) 1 : ℝ) + 3 * (lucasU (kJacobsthalParams 1) 1 : ℝ) * x) ^
          ((0 : ℤ) - 1) := by
  simp [lucasU_zero]

-- A client recovers J₂ from the formula by integrating the constant 1.
example : (lucasU (kJacobsthalParams 1) (2 * 1) : ℝ) = 1 := by
  rw [jacobsthal_mul_eq_integral 2 1]
  norm_num [lucasU_kJacobsthalParams_two, intervalIntegral.integral_const]
