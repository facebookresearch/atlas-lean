/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Checks of the half-angle integral at regular and singular exponents -/

open MetaMathlibExt Complex Real Set

-- At zero exponents the normalization is π, not π/2.
example : (∫ x in (0 : ℝ)..π,
    (Real.cos (x / 2) : ℂ) ^ (0 : ℂ) * (Real.sin (x / 2) : ℂ) ^ (0 : ℂ)) = π := by
  rw [integral_cos_half_cpow_mul_sin_half_cpow 0 0 (by norm_num) (by norm_num)]
  simp [gammaBinom, Complex.Gamma_one]

-- Evaluate the subfamily with u = 1 independently using t = sin(x/2).
private lemma cos_half_mul_sin_half_cpow (v : ℂ) (hv : -1 < v.re) :
    (∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) ^ (1 : ℂ) * (Real.sin (x / 2) : ℂ) ^ v) =
      2 / (v + 1) := by
  let f (x : ℝ) := Real.sin (x / 2)
  let d (x : ℝ) := Real.cos (x / 2) / 2
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    simpa [f, d, div_eq_mul_inv] using ((hasDerivAt_id x).div_const 2).sin
  have hp : ∀ x ∈ Ioo (min 0 π) (max 0 π), 0 ≤ d x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    intro x hx
    exact div_nonneg (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).le zero_le_two
  have eqn := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun t : ℝ ↦ (t : ℂ) ^ v) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hd x) hp
  have hn : v + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  simp only [Function.comp_apply, Complex.real_smul, d, Complex.ofReal_div, Complex.ofReal_ofNat,
    f, zero_div, Real.sin_zero, Real.sin_pi_div_two, integral_cpow (Or.inl hv),
    Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow hn,
    sub_zero] at eqn
  calc
    _ = 2 * ∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) / 2 * (Real.sin (x / 2) : ℂ) ^ v := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [Complex.cpow_one]
      ring
    _ = _ := by rw [eqn]; ring

-- Compare the binomial expression to 1 at u = v = 1.
example : (2 : ℂ) ^ (-(1 : ℂ) - 1) * π * gammaBinom 1 (1 / 2) * gammaBinom 1 (1 / 2) *
    (gammaBinom ((1 + 1) / 2) (1 / 2))⁻¹ = 1 := by
  rw [← integral_cos_half_cpow_mul_sin_half_cpow 1 1 (by norm_num) (by norm_num),
    cos_half_mul_sin_half_cpow 1 (by norm_num)]
  norm_num

-- An integrable singularity with a nonzero imaginary exponent; conjugating the
-- power or taking only its real part gives a different answer.
example : let v : ℂ := (-1 + I) / 2
    (2 : ℂ) ^ (-1 - v) * π * gammaBinom 1 (1 / 2) * gammaBinom v (v / 2) *
      (gammaBinom ((1 + v) / 2) (1 / 2))⁻¹ = 2 - 2 * I := by
  dsimp only
  have hv : -1 < (((-1 + I) / 2 : ℂ)).re := by norm_num [Complex.div_ofNat_re]
  rw [← integral_cos_half_cpow_mul_sin_half_cpow 1 _ (by norm_num) hv,
    cos_half_mul_sin_half_cpow _ hv]
  apply (div_eq_iff (by norm_num [Complex.ext_iff, Complex.div_ofNat_re])).2
  linear_combination I_mul_I

-- The final binomial coefficient is 2, so this detects omitting its inverse.
example : (∫ x in (0 : ℝ)..π,
    (Real.cos (x / 2) : ℂ) ^ (2 : ℂ) * (Real.sin (x / 2) : ℂ) ^ (2 : ℂ)) = π / 8 := by
  rw [integral_cos_half_cpow_mul_sin_half_cpow 2 2 (by norm_num) (by norm_num)]
  norm_num [gammaBinom, Complex.cpow_neg]
  ring

-- Evaluate the sine square directly, then compare with the complex binomial expression.
private theorem integral_sin_half_cpow_two :
    (∫ x in (0 : ℝ)..Real.pi, (Real.sin (x / 2) : ℂ) ^ (2 : ℂ)) = (Real.pi : ℂ) / 2 := by
  have h : (∫ x in (0 : ℝ)..Real.pi, Real.sin (x / 2) ^ 2) = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_div (fun t : ℝ ↦ Real.sin t ^ 2) (by norm_num),
      zero_div, integral_sin_sq]
    simp [Real.cos_pi_div_two, smul_eq_mul]
    ring
  have hpow (x : ℝ) : (Real.sin (x / 2) : ℂ) ^ (2 : ℂ) =
      ((Real.sin (x / 2) ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact Complex.cpow_natCast _ 2
  simp only [hpow, intervalIntegral.integral_ofReal, h, Complex.ofReal_div, Complex.ofReal_ofNat]

example : (2 : ℂ) ^ (-(2 : ℂ)) * Real.pi * gammaBinom 2 (2 / 2) = (Real.pi : ℂ) / 2 := by
  rw [← integral_sin_half_cpow 2 (by norm_num), integral_sin_half_cpow_two]

-- For sine exponent one, the antiderivative gives the whole-angle integral directly.
private theorem cos_pow_mul_sin_fixture (m : ℕ) :
    (∫ x in (0 : ℝ)..π, (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ (1 : ℂ)) =
      (((1 - (-1 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) : ℝ) : ℂ) := by
  let F (x : ℝ) : ℝ := -(Real.cos x ^ (m + 1)) / ((m : ℝ) + 1)
  have hder (x : ℝ) : HasDerivAt F (Real.cos x ^ m * Real.sin x) x := by
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    convert (((Real.hasDerivAt_cos x).pow (m + 1)).neg.div_const ((m : ℝ) + 1)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  have hcont : Continuous (fun x : ℝ ↦ Real.cos x ^ m * Real.sin x) := by fun_prop
  simp only [Complex.cpow_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
    (hcont.intervalIntegrable 0 π)]
  simp only [F, Real.cos_pi, Real.cos_zero, one_pow]
  congr 1
  ring

example : (∫ x in (0 : ℝ)..π, (Real.cos x : ℂ) ^ (1 : ℕ) * (Real.sin x : ℂ) ^ (1 : ℂ)) = 0 := by
  rw [cos_pow_mul_sin_fixture]
  norm_num

private theorem cos_sq_mul_sin_fixture :
    (∫ x in (0 : ℝ)..π, (Real.cos x : ℂ) ^ (2 : ℕ) * (Real.sin x : ℂ) ^ (1 : ℂ)) = 2 / 3 := by
  rw [cos_pow_mul_sin_fixture]
  norm_num [Complex.ofReal_div]

-- The opaque binomial expression must match the independent even-case evaluation.
example :
    (2 : ℂ) ^ (-(2 : ℂ) - 1) * π * gammaBinom 2 (2 / 2) * gammaBinom 1 (1 / 2) *
      (gammaBinom ((2 + 1) / 2) (2 / 2))⁻¹ = 2 / 3 := by
  have h := integral_cos_pow_mul_sin_cpow 2 1 (by norm_num)
  rw [ite_eq_left (by decide : Even (2 : ℕ)), cos_sq_mul_sin_fixture] at h
  exact h.symm

-- Cancellation also applies to an integrable singular, nonreal sine power.
example :
    (∫ x in (0 : ℝ)..π, (Real.cos x : ℂ) ^ (3 : ℕ) * (Real.sin x : ℂ) ^ ((-1 + I) / 2)) = 0 := by
  have hv : -1 < (((-1 + I) / 2 : ℂ)).re := by norm_num [Complex.div_ofNat_re]
  simpa only [ite_eq_right (by decide : ¬ Even (3 : ℕ))] using integral_cos_pow_mul_sin_cpow 3 _ hv

-- The degree-two case contains both endpoints and a genuinely weighted middle term.
example : (∑ k ∈ Finset.range 3,
    ((2 : ℕ).choose k : ℂ) * gammaBinom (2 * k) k * gammaBinom (4 - 2 * k) (2 - k) *
      (gammaBinom 2 k)⁻¹) = 16 := by
  have h := sum_choose_gammaBinom_convolution 2 0 (by norm_num)
  norm_num [Finset.sum_range_succ, gammaBinom] at h ⊢

-- Negative fractional exponents remain in the range of the integral proof.
example : (∑ k ∈ Finset.range 2,
    ((1 : ℕ).choose k : ℂ) * gammaBinom (2 * k - 1 / 2) ((2 * k - 1 / 2) / 2) *
      gammaBinom (2 - 2 * k - 1 / 2) ((2 - 2 * k - 1 / 2) / 2) *
      (gammaBinom (1 / 2) ((2 * k - 1 / 2) / 2))⁻¹) =
    4 * gammaBinom (-1 / 2) (-1 / 4) := by
  convert sum_choose_gammaBinom_convolution 1 (-1 / 2) (by norm_num) using 1
  · apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring_nf
  · norm_num
