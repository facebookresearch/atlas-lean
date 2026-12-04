/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineInterlacing
import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MetaMathlibExt Filter Polynomial

noncomputable section

example (z : ℂ) : (modelPolynomial 0).eval z = 2 := by
  norm_num [eval_modelPolynomial]

example (z : ℂ) : (modelPolynomial 1).eval z = 2 * z + 1 := by
  norm_num [eval_modelPolynomial, Finset.prod_range_succ]
  ring

private lemma model_two_eval (z : ℂ) : (modelPolynomial 2).eval z = z ^ 2 + z + 1 := by
  norm_num [eval_modelPolynomial, Finset.prod_range_succ, Nat.factorial]
  ring

private def offset : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

-- Compute both roots directly from the quadratic, without the phase characterization.
private lemma model_two_roots (z : ℂ) : (modelPolynomial 2).IsRoot z ↔
    z = -(1 / 2 : ℝ) + offset ∨ z = -(1 / 2 : ℝ) - offset := by
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq' : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast hsq
  have ho : offset ^ 2 = -(3 / 4 : ℂ) := by
    simp [offset, mul_pow, Complex.I_sq, Complex.ofReal_div, div_pow, hsq']
    ring
  have hfactor : z ^ 2 + z + 1 =
      (z - (-(1 / 2 : ℝ) + offset)) * (z - (-(1 / 2 : ℝ) - offset)) := by
    push_cast
    linear_combination ho
  rw [Polynomial.IsRoot, model_two_eval, hfactor, mul_eq_zero]
  exact or_congr sub_eq_zero sub_eq_zero

example : (modelPolynomial 2).IsRoot (-(1 / 2 : ℝ) + offset) ∧
    ∀ z : ℂ, (modelPolynomial 2).IsRoot z →
      z.re = -(1 / 2) ∧ ‖z‖ = 1 ∧ ‖z + (1 / 2 : ℝ)‖ = Real.sqrt 3 / 2 := by
  refine ⟨(model_two_roots _).2 (Or.inl rfl), ?_⟩
  intro z hz
  have hr (s : ℝ) (hs : s ^ 2 = 3) : ‖(⟨-(1 / 2), s / 2⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), Complex.sq_norm]
    simp only [Complex.normSq_apply]
    linarith
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases (model_two_roots _).1 hz with rfl | rfl
  · refine ⟨by simp [offset, Complex.mul_re], ?_, ?_⟩
    · convert hr (Real.sqrt 3) hsq using 1
      congr 1
      apply Complex.ext <;> simp [offset, Complex.mul_re, Complex.mul_im]
    · have h : -(1 / 2 : ℝ) + offset + (1 / 2 : ℝ) = offset := by ring
      rw [h]
      simp [offset, Complex.norm_real, Real.norm_eq_abs]
  · refine ⟨by simp [offset, Complex.mul_re], ?_, ?_⟩
    · convert hr (-Real.sqrt 3) (by simp [hsq]) using 1
      congr 1
      apply Complex.ext <;> simp [offset, Complex.mul_re, Complex.mul_im, neg_div]
    · have h : -(1 / 2 : ℝ) - offset + (1 / 2 : ℝ) = -offset := by ring
      rw [h]
      simp [offset, Complex.norm_real, Real.norm_eq_abs]

open Real in
private lemma model_two_phase :
    (∑ j ∈ Finset.range 2, arctan (((j : ℝ) + 1 / 2) / (√3 / 2))) = π / 2 := by
  have hsq : (√(3 : ℝ)) ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 : (1 / 2 : ℝ) / (√3 / 2) = (√3)⁻¹ := by field_simp
  have h1 : (1 + 1 / 2 : ℝ) / (√3 / 2) = √3 := by
    apply (div_eq_iff (by positivity)).2
    nlinarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Nat.cast_one, zero_add]
  rw [h0, h1, arctan_inv_sqrt_three, arctan_sqrt_three]
  ring

-- Identify the theorem's witness using the independent quadratic roots, then check its
-- phase against the independent calculation and apply its bound to the lower root.
open Real in
example : ∃ t : ℝ, t = √3 / 2 ∧
    (∑ j ∈ Finset.range 2, arctan (((j : ℝ) + 1 / 2) / t)) =
      (∑ j ∈ Finset.range 2, arctan (((j : ℝ) + 1 / 2) / (√3 / 2))) ∧
    |((-(1 / 2 : ℝ) - offset : ℂ).im)| ≤ t := by
  obtain ⟨t, ht, hroot, hphase, hall⟩ := pBasis_zero_maximal_root_height 2 (by decide)
  have hroots (z : ℂ) : (pBasis 2 0).IsRoot z ↔ (modelPolynomial 2).IsRoot z := by
    simp only [Polynomial.IsRoot, pBasis_zero_eq_falling_products 2 (by decide),
      eval_modelPolynomial, eval_add, eval_prod, eval_X, eval_C]
    have hscale : ((Nat.factorial 2 : ℂ)⁻¹) ≠ 0 := by norm_num [Nat.factorial]
    simp only [mul_eq_zero, hscale, false_or]
  have height_eq : t = √3 / 2 := by
    rcases (model_two_roots _).mp ((hroots _).mp hroot) with hz | hz
    · simpa [offset, Complex.mul_im] using congrArg Complex.im hz
    · have hneg : t = -(√3 / 2) := by
        simpa [offset, Complex.mul_im] using congrArg Complex.im hz
      linarith [show 0 ≤ √(3 : ℝ) / 2 by positivity]
  have hlower : (pBasis 2 0).IsRoot (-(1 / 2 : ℝ) - offset) :=
    (hroots _).mpr ((model_two_roots _).mpr (Or.inr rfl))
  exact ⟨t, height_eq, hphase.trans model_two_phase.symm, (hall _ hlower).2⟩

-- A client can turn the asymptotic conclusion into an eventual absolute error bound.
example (β : ℕ → ℂ)
    (hβ : ∀ d, 0 < d → (modelPolynomial d).IsRoot (β d) ∧
      ∀ z : ℂ, (modelPolynomial d).IsRoot z → ‖z‖ ≤ ‖β d‖) :
    ∃ C : ℝ, ∀ᶠ d in atTop, |‖β d + (1 / 2 : ℝ)‖ - (d : ℝ) ^ 2 / Real.pi| ≤ C := by
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using
    Asymptotics.isBigO_iff.mp (maximal_model_root_asymptotic β hβ)
