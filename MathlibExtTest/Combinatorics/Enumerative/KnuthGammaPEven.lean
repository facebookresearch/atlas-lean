/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein

/-! # Regression for Adegoke's even-index transform of the left exponents -/

open Finset MetaMathlibExt

-- At v = 0 the degree-zero and degree-one weights are both 1 (before the alternating sign).
-- Evaluate the half-angle integrals directly rather than using the polynomial moment transform.
private lemma weights_at_zero : gammaBinom 0 0 = 1 ∧
    (1 / 2 : ℂ) * gammaBinom 2 1 * (gammaBinom 1 0)⁻¹ = 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 := integral_cos_half_cpow_mul_sin_half_cpow 0 0 (by norm_num) (by norm_num)
  have hzero : gammaBinom 0 0 = 1 := by
    norm_num [intervalIntegral.integral_const, Complex.real_smul] at h0
    apply mul_left_cancel₀ hπ
    calc
      (Real.pi : ℂ) * gammaBinom 0 0 =
          (Real.pi : ℂ) * gammaBinom 0 0 * gammaBinom 0 0 * (gammaBinom 0 0)⁻¹ := by
        rw [mul_assoc (Real.pi : ℂ), mul_assoc (Real.pi : ℂ), mul_self_mul_inv]
      _ = _ := by rw [← h0, mul_one]
  refine ⟨hzero, ?_⟩
  have h1 := integral_cos_half_cpow_mul_sin_half_cpow 0 2 (by norm_num) (by norm_num)
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num] at h1
  simp only [Complex.cpow_natCast, Complex.cpow_zero, one_mul] at h1
  have hs : (∫ x in (0 : ℝ)..Real.pi, (Real.sin (x / 2)) ^ (2 : ℕ)) = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_div (f := fun x => Real.sin x ^ (2 : ℕ)) (by norm_num),
      zero_div, integral_sin_sq]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two, smul_eq_mul]
    ring
  simp only [← Complex.ofReal_pow, intervalIntegral.integral_ofReal, hs] at h1
  norm_num [hzero, Complex.ofReal_div, Complex.cpow_neg, Complex.cpow_ofNat] at h1
  apply mul_left_cancel₀ hπ
  linear_combination 2 * h1.symm

-- The polynomial identity is 2 + (1 + t) = 3 + t. The nonzero degree-one term on the left
-- of that identity has odd exponent and drops out, but the shifted degree-one term contributes -1.
private def f (k : ℕ) : ℂ := if k = 0 then 2 else 1
private def g (k : ℕ) : ℂ := if k = 0 then 3 else 1

example : (∑ k ∈ Icc 0 1, g k * (-1) ^ k / 2 ^ k *
    gammaBinom (2 * k + 0) ((2 * k + 0) / 2) * (gammaBinom (k + 0) (0 / 2))⁻¹) = 2 := by
  rw [show Icc 0 1 = {0, 1} by decide]
  norm_num [g, weights_at_zero.1]
  linear_combination -weights_at_zero.2

example : (∑ k ∈ Icc ((0 + 1) / 2) (1 / 2),
    (-1) ^ (2 * k) * f (2 * k) / 2 ^ (2 * k) *
      gammaBinom ((2 * k : ℕ) : ℂ) ((2 * k : ℕ) / (2 : ℂ)) *
      (gammaBinom (((2 * k : ℕ) + 0) / 2) (0 / 2))⁻¹) = 2 := by
  norm_num [f, weights_at_zero.1]

example :
    ∑ k ∈ Icc 0 1, g k * (-1) ^ k / 2 ^ k * gammaBinom (2 * k + 0) ((2 * k + 0) / 2) *
      (gammaBinom (k + 0) (0 / 2))⁻¹ =
    ∑ k ∈ Icc ((0 + 1) / 2) (1 / 2),
      (-1) ^ (2 * k) * f (2 * k) / 2 ^ (2 * k) *
        gammaBinom ((2 * k : ℕ) : ℂ) ((2 * k : ℕ) / (2 : ℂ)) *
        (gammaBinom (((2 * k : ℕ) + 0) / 2) (0 / 2))⁻¹ := by
  apply sum_gammaBinom_of_binomial_poly_identity_p_even 0 1 0 1 f g id id
  · intro t
    rw [show Icc 0 1 = {0, 1} by decide]
    norm_num [f, g]
    ring
  · intro j _
    exact even_two_mul j
  · intro j _
    exact odd_two_mul_add_one j
  · norm_num
