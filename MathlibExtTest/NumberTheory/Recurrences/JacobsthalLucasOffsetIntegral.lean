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
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.JacobsthalLucasOffsetIntegral
import MathlibExt.NumberTheory.Recurrences.KJacobsthalBinet

open MetaMathlibExt

local notation "J₂" => (lucasU (kJacobsthalParams 1) 2 : ℝ)
local notation "j₂" => (lucasV (kJacobsthalParams 1) 2 : ℝ)

-- At ℓ = r = 2 and n = 0, the reciprocal cancels on the whole interval.
example : j₂ = 1 / 2 ^ (0 + 1 : ℕ) * ∫ x in (-1 : ℝ)..1,
    (9 * 0 * J₂ * J₂ + j₂ * j₂ + 3 * (0 + 1) * J₂ * j₂ * x) *
      (j₂ + 3 * J₂ * x) ^ ((0 : ℤ) - 1) := by
  have h : (∫ x in (-1 : ℝ)..1, (25 + 15 * x) * (5 + 3 * x)⁻¹) =
      ∫ _ in (-1 : ℝ)..1, (5 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx' : 5 + 3 * x ≠ 0 := by linarith [hx.1]
    change (25 + 15 * x) * (5 + 3 * x)⁻¹ = 5
    rw [show 25 + 15 * x = 5 * (5 + 3 * x) by ring, mul_assoc, mul_inv_cancel₀ hx', mul_one]
  norm_num [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two, zpow_neg_one, h,
    intervalIntegral.integral_const]

-- At ℓ = r = 2 and n = 1, the integrand is 34 + 30x, whose integral is 68.
private theorem integral_value : 1 / 2 ^ (1 + 1 : ℕ) * ∫ x in (-1 : ℝ)..1,
    (9 * 1 * J₂ * J₂ + j₂ * j₂ + 3 * (1 + 1) * J₂ * j₂ * x) *
      (j₂ + 3 * J₂ * x) ^ ((1 : ℤ) - 1) = 17 := by
  have hlinear : IntervalIntegrable (fun x : ℝ => 30 * x) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  have h : (∫ x in (-1 : ℝ)..1, 34 + 30 * x) = 68 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hlinear,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num [intervalIntegral.integral_const]
  norm_num [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two, h]

-- A client obtains j₄ = 17 from the public formula and the computed integral.
example : (lucasV (kJacobsthalParams 1) (2 * 1 + 2) : ℝ) = 17 := by
  rw [jacobsthalLucas_mul_add_eq_integral 2 1 2]
  simpa only [Nat.cast_one] using integral_value

-- At ℓ = n = 2 the integrand expands to 25 + 60x + 27x²; its integral is 68.
private theorem multiples_integral_value : 1 / 2 ^ (2 : ℕ) * ∫ x in (-1 : ℝ)..1,
    (j₂ + 3 * (2 + 1) * J₂ * x) * (j₂ + 3 * J₂ * x) ^ ((2 : ℤ) - 1) = 17 := by
  have hlinear : IntervalIntegrable (fun x : ℝ => 60 * x) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  have hquad : IntervalIntegrable (fun x : ℝ => 27 * x ^ 2) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable ..
  have h : (∫ x in (-1 : ℝ)..1, (5 + 9 * x) * (5 + 3 * x)) = 68 := by
    calc
      _ = ∫ x in (-1 : ℝ)..1, 25 + 60 * x + 27 * x ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = 68 := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add hlinear) hquad,
          intervalIntegral.integral_add intervalIntegrable_const hlinear,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_id, integral_pow]
        norm_num [intervalIntegral.integral_const]
  norm_num [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two, zpow_one, h]

-- Independently check j₄ = 17 by the Binet equations and compare with the integral.
example : (lucasV (kJacobsthalParams 1) (2 * 2) : ℝ) = 1 / 2 ^ (2 : ℕ) * ∫ x in (-1 : ℝ)..1,
    (j₂ + 3 * (2 + 1) * J₂ * x) * (j₂ + 3 * J₂ * x) ^ ((2 : ℤ) - 1) := by
  rw [multiples_integral_value]
  obtain ⟨hp, hm, _⟩ := kJacobsthal_binet_identities 1 4
  norm_num at hp hm
  linarith

-- A client recovers j₄ from the public multiples formula and the computed integral.
example : (lucasV (kJacobsthalParams 1) (2 * 2) : ℝ) = 17 := by
  rw [jacobsthalLucas_mul_eq_integral 2 2]
  simpa only [Nat.cast_ofNat] using multiples_integral_value
