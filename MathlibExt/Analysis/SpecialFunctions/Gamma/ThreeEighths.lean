/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The real Gamma function at three eighths

The value of `Γ(3/8)` in terms of `Γ(1/4)` and `Γ(1/8)`, in product and solved forms.

The proofs are copied from this repository's formalization of Vidūnas's paper
*Expressions for values of the gamma function* (arXiv:math/0403510v1, p. 3),
`FormalizedPapers/Analysis/Vidunas2004/GammaValues/ThreeEighths.lean`.
-/

public section

namespace Real

/-- Product form of the `Γ(3/8)` formula: `Γ(3/8) Γ(1/4) √(√2 + 1) = √π Γ(1/8)`. -/
theorem Gamma_three_eighths_mul :
  Gamma (3/8 : ℝ) * Gamma (1/4 : ℝ) * sqrt (sqrt 2 + 1) = sqrt π * Gamma (1/8 : ℝ) := by
  have h58_pos : (0:ℝ) < Gamma (5/8 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have h14_pos : (0:ℝ) < Gamma (1/4 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have hpi_pos : (0:ℝ) < π := pi_pos
  have hsqrt2_pos : (0:ℝ) < sqrt 2 := sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2)
  have hsin_pos : (0:ℝ) < sin (π * (3/8)) := by
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [pi_pos]
  have hsin_ne : sin (π * (3/8)) ≠ 0 := ne_of_gt hsin_pos
  have h58_ne : Gamma (5/8 : ℝ) ≠ 0 := ne_of_gt h58_pos
  have h14_ne : Gamma (1/4 : ℝ) ≠ 0 := ne_of_gt h14_pos
  have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt hpi_pos
  have hspi_pos : (0:ℝ) < sqrt π := sqrt_pos_of_pos pi_pos
  have hspi_ne : sqrt π ≠ 0 := ne_of_gt hspi_pos
  have dup : Gamma (1/8 : ℝ) * Gamma (5/8 : ℝ) = Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) * sqrt π := by
    have h := Gamma_mul_Gamma_add_half (1/8 : ℝ)
    convert h using 2 <;> norm_num
  have gamma_refl : Gamma (3/8 : ℝ) * Gamma (5/8 : ℝ) = π / sin (π * (3/8)) := by
    have h := Gamma_mul_Gamma_one_sub (3/8 : ℝ)
    convert h using 2
    norm_num
  have h2_34_pos : (0:ℝ) < (2:ℝ)^((3:ℝ)/4) := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _
  have h2_34_ne : (2:ℝ)^((3:ℝ)/4) ≠ 0 := ne_of_gt h2_34_pos
  have rpow_sq : ((2:ℝ)^((3:ℝ)/4))^2 = 2 * sqrt 2 := by
    have step1 : ((2:ℝ)^((3:ℝ)/4))^2 = (2:ℝ)^((3:ℝ)/4) * (2:ℝ)^((3:ℝ)/4) := by ring
    rw [step1, ← rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
    rw [show (3 : ℝ) / 2 = 1 + 1/2 from by norm_num,
        rpow_add (by norm_num : (0:ℝ) < 2), rpow_one, ← sqrt_eq_rpow]
  have sin_sq : sin (π * (3/8)) ^ 2 = (2 + sqrt 2) / 4 := by
    have hsin_eq : sin (π * (3/8)) = cos (π / 8) := by
      have : π * (3 / 8) = π / 2 - π / 8 := by ring
      rw [this, sin_pi_div_two_sub]
    rw [hsin_eq]
    have hcos_double : cos (π / 4) = 2 * cos (π / 8) ^ 2 - 1 := by
      have h := cos_two_mul (π / 8)
      convert h using 2
      ring
    have : cos (π / 8) ^ 2 = (1 + cos (π / 4)) / 2 := by linarith
    rw [this, cos_pi_div_four]
    ring
  have num_id : 2 * sqrt 2 * ((2 + sqrt 2) / 4) = sqrt 2 + 1 := by
    have hsq : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith
  have key_sq : ((2:ℝ)^((3:ℝ)/4) * sin (π * (3/8))) ^ 2 = sqrt 2 + 1 := by
    have : ((2:ℝ)^((3:ℝ)/4) * sin (π * (3/8))) ^ 2 =
           ((2:ℝ)^((3:ℝ)/4))^2 * sin (π * (3/8)) ^ 2 := by ring
    rw [this, rpow_sq, sin_sq, num_id]
  have key_nn : (0:ℝ) ≤ (2:ℝ)^((3:ℝ)/4) * sin (π * (3/8)) :=
    le_of_lt (mul_pos h2_34_pos hsin_pos)
  have key : sqrt (sqrt 2 + 1) = (2:ℝ)^((3:ℝ)/4) * sin (π * (3/8)) := by
    rw [← key_sq, sqrt_sq key_nn]
  suffices h : Gamma (3/8 : ℝ) * Gamma (1/4 : ℝ) * sqrt (sqrt 2 + 1) * Gamma (5/8 : ℝ) =
               sqrt π * Gamma (1/8 : ℝ) * Gamma (5/8 : ℝ) from
    mul_right_cancel₀ h58_ne h
  have lhs_rw : Gamma (3/8 : ℝ) * Gamma (1/4 : ℝ) * sqrt (sqrt 2 + 1) * Gamma (5/8 : ℝ) =
                (Gamma (3/8 : ℝ) * Gamma (5/8 : ℝ)) * (Gamma (1/4 : ℝ) * sqrt (sqrt 2 + 1)) := by ring
  have rhs_rw : sqrt π * Gamma (1/8 : ℝ) * Gamma (5/8 : ℝ) =
                sqrt π * (Gamma (1/8 : ℝ) * Gamma (5/8 : ℝ)) := by ring
  rw [lhs_rw, gamma_refl, rhs_rw, dup, key]
  have hspi_sq : sqrt π * sqrt π = π := mul_self_sqrt (le_of_lt hpi_pos)
  have lhs_eq : π / sin (π * (3/8)) * (Gamma (1/4 : ℝ) * ((2:ℝ)^((3:ℝ)/4) * sin (π * (3/8)))) =
                π * Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) := by
    have h : π / sin (π * (3/8)) * (Gamma (1/4 : ℝ) * ((2:ℝ)^((3:ℝ)/4) * sin (π * (3/8)))) =
             π * (sin (π * (3/8)))⁻¹ * (Gamma (1/4 : ℝ) * ((2:ℝ)^((3:ℝ)/4) * sin (π * (3/8)))) := by
      rw [div_eq_mul_inv]
    rw [h]
    have h2 : π * (sin (π * (3/8)))⁻¹ * (Gamma (1/4 : ℝ) * ((2:ℝ)^((3:ℝ)/4) * sin (π * (3/8)))) =
              π * Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) * ((sin (π * (3/8)))⁻¹ * sin (π * (3/8))) := by ring
    rw [h2, inv_mul_cancel₀ hsin_ne, mul_one]
  have rhs_eq : sqrt π * (Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) * sqrt π) =
                π * Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) := by
    have h : sqrt π * (Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) * sqrt π) =
             (sqrt π * sqrt π) * Gamma (1/4 : ℝ) * (2:ℝ)^((3:ℝ)/4) := by ring
    rw [h, hspi_sq]
  linarith


/-- Vidūnas, formula list p. 3: `Γ(3/8) = √π √(√2 − 1) Γ(1/4)⁻¹ Γ(1/8)`. -/
theorem Gamma_three_eighths :
    Real.Gamma (3 / 8) =
      √Real.pi * √(√2 - 1) * (Real.Gamma (1 / 4))⁻¹ * Real.Gamma (1 / 8) := by
  have h := Gamma_three_eighths_mul
  have h14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2 : 1 ≤ √(2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hs : √(√2 - 1) * √(√2 + 1) = 1 := by
    rw [← Real.sqrt_mul (by linarith)]
    have : (√2 - 1) * (√2 + 1) = (1 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [this, Real.sqrt_one]
  field_simp
  linear_combination √(√2 - 1) * h - Real.Gamma (3 / 8) * Real.Gamma (1 / 4) * hs

end Real
