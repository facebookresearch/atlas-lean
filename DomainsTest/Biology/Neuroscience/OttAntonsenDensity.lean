/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OttAntonsenDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex MeasureTheory WantedExt.Biology.Neuroscience.OttAntonsenWanted
open Domains.Biology.Neuroscience.OttAntonsenDensity

-- The off-center check distinguishes the conjugate center from the unconjugated one.
private theorem density_special_values :
    (poissonDensity 0 = fun _ ↦ (2 * Real.pi)⁻¹) ∧
    poissonDensity (I / 2) (Real.pi / 2) = (1 / 3 : ℝ) / (2 * Real.pi) := by
  constructor
  · funext θ
    simp [poissonDensity_eq_div_norm_sq, one_div]
  · rw [poissonDensity_eq_div_norm_sq]
    push_cast
    rw [exp_pi_div_two_mul_I, mul_comm (2 * Real.pi), ← div_div]
    simp only [← normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]

example (θ : ℝ) : 0 < poissonDensity 0 θ := by
  rw [density_special_values.1]
  positivity

example : poissonDensity (I / 2) (Real.pi / 2) = (1 / 3 : ℝ) / (2 * Real.pi) :=
  density_special_values.2

example : (∫ θ in (0 : ℝ)..2 * Real.pi, poissonDensity 0 θ) = 1 := by
  rw [density_special_values.1, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_inv_cancel₀ (by positivity)]

-- The two endpoint exponentials are both one, so direct integration gives zero.
example : (∫ θ in (0 : ℝ)..2 * Real.pi, (poissonDensity 0 θ : ℂ) * exp (θ * I)) =
    (starRingEnd ℂ) 0 := by
  simp only [density_special_values.1, intervalIntegral.integral_const_mul, map_zero]
  simp_rw [mul_comm _ I]
  rw [integral_exp_mul_complex I_ne_zero, mul_comm I]
  push_cast
  simp [Complex.exp_two_pi_mul_I]

-- Client check of the unchanged theorem interface.
example : (∫ θ in (0 : ℝ)..2 * Real.pi, poissonDensity 0 θ) = 1 :=
  (poissonDensity_moments 0 (by simp)).2.1
