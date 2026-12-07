/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthTwoParameterGammaBinomialTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Complex Finset MetaMathlibExt

private theorem pi_ne_zero : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

-- The constant moment comes from integrating 1 over [0, π].
private theorem constant_moment :
    gammaBinom 0 0 * gammaBinom 0 0 * (gammaBinom 0 0)⁻¹ = (1 : ℂ) := by
  have h := integral_cos_half_cpow_mul_sin_half_cpow 0 0 (by norm_num) (by norm_num)
  apply mul_left_cancel₀ pi_ne_zero
  simpa [mul_assoc, intervalIntegral.integral_const, Complex.real_smul] using h.symm

-- The quadratic moment uses sin²(x/2); reflecting x ↦ π - x gives the cosine moment.
private theorem quadratic_moment :
    (1 : ℂ) / 2 ^ (2 * 1 : ℕ) * gammaBinom 0 0 * gammaBinom 2 1 *
      (gammaBinom 1 0)⁻¹ = 1 / 2 := by
  have hSin : (∫ x in (0 : ℝ)..Real.pi, (Real.sin (x / 2) : ℂ) ^ (2 : ℕ)) =
      (Real.pi : ℂ) / 2 := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_div (fun z : ℝ => Real.sin z ^ (2 : ℕ)) (c := 2) (by norm_num),
      zero_div, integral_sin_sq]
    simp only [Real.sin_zero, Real.cos_pi_div_two, zero_mul, mul_zero, sub_self,
      zero_add, sub_zero, smul_eq_mul]
    push_cast
    ring
  have h := integral_cos_half_cpow_mul_sin_half_cpow 0 2 (by norm_num) (by norm_num)
  have hpow : (2 : ℂ) ^ (- (2 : ℂ)) = (1 : ℂ) / 4 := by
    rw [Complex.cpow_neg, Complex.cpow_two]
    norm_num
  simp only [Complex.cpow_zero, one_mul, zero_div, zero_add, neg_zero, zero_sub,
    Complex.cpow_two] at h
  rw [hSin, hpow] at h
  norm_num at h
  apply mul_left_cancel₀ pi_ne_zero
  calc
    _ = (1 : ℂ) / 4 * Real.pi * gammaBinom 0 0 * gammaBinom 2 1 * (gammaBinom 1 0)⁻¹ := by ring
    _ = (Real.pi : ℂ) / 2 := h.symm
    _ = _ := by ring

-- For 1 + t at u = v = 0, the left-hand side has just the quadratic moment.
example : ∑ _ ∈ Icc (0 : ℕ) 0,
    (1 : ℂ) / 2 ^ (2 * 1 : ℕ) * gammaBinom 0 0 * gammaBinom 2 1 * (gammaBinom 1 0)⁻¹ = 1 / 2 := by
  rw [show Icc (0 : ℕ) 0 = {0} by decide, sum_singleton]
  exact quadratic_moment

-- The alternating right-hand side is the constant moment minus the quadratic moment.
example : ∑ k ∈ Icc (0 : ℕ) 1,
    (-1 : ℂ) ^ k / 2 ^ (2 * k) * gammaBinom 0 0 * gammaBinom (2 * k) k *
      (gammaBinom k 0)⁻¹ = 1 / 2 := by
  rw [show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton]
  calc
    _ = gammaBinom 0 0 * gammaBinom 0 0 * (gammaBinom 0 0)⁻¹ -
        (1 : ℂ) / 2 ^ (2 * 1 : ℕ) * gammaBinom 0 0 * gammaBinom 2 1 * (gammaBinom 1 0)⁻¹ := by
      norm_num [sub_eq_add_neg]
    _ = _ := by rw [quadratic_moment, constant_moment]; norm_num

example : (1 : ℂ) / 2 ^ (2 * 1 : ℕ) * gammaBinom 0 0 * gammaBinom 2 1 *
    (gammaBinom 1 0)⁻¹ = ∑ k ∈ Icc (0 : ℕ) 1,
      (-1 : ℂ) ^ k / 2 ^ (2 * k) * gammaBinom 0 0 * gammaBinom (2 * k) k * (gammaBinom k 0)⁻¹ := by
  have hP (t : ℂ) : ∑ _ ∈ Icc (0 : ℕ) 0, 1 * (1 + t) ^ (1 : ℕ) =
      ∑ k ∈ Icc (0 : ℕ) 1, 1 * t ^ k := by
    rw [show Icc (0 : ℕ) 0 = {0} by decide, sum_singleton,
      show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton]
    simp
  have h := sum_two_param_gammaBinom_of_binomial_poly_identity 0 0 0 1
    (fun _ => 1) (fun _ => 1) (fun _ => 1) id hP 0 0 (by norm_num) (by norm_num)
  rw [show Icc (0 : ℕ) 0 = {0} by decide, sum_singleton,
    show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton] at h
  rw [show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton]
  norm_num at h ⊢
  exact h
