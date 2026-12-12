/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciRootError
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Order.IntermediateValue

/-! # Recovering the next Tribonacci number by rounding -/

open Real MetaMathlibExt

-- Construct the conjugate using the quadratic left after removing the real root.
-- The root interval also gives a usable lower bound on the denominator in the estimate.
private lemma nonreal_root {a : ℝ} (ha : a ^ 3 = a ^ 2 + a + 1) (hl : 3 / 2 ≤ a) (hu : a ≤ 2) :
    ∃ b : ℂ, b ^ 3 = b ^ 2 + b + 1 ∧ b.im ≠ 0 ∧ 1 ≤ ‖b - (starRingEnd ℂ) b‖ := by
  let u := (1 - a) / 2
  have hpos : 0 < a := by linarith
  have hinv : 1 / 2 ≤ a⁻¹ := by rw [← one_div, le_div_iff₀ hpos]; linarith
  have hsq : u ^ 2 ≤ 1 / 4 := by
    dsimp [u]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ a)]
  let v := √(a⁻¹ - u ^ 2)
  have hv : v ^ 2 = a⁻¹ - u ^ 2 := Real.sq_sqrt (by linarith)
  have hv₀ : 1 / 2 ≤ v := by nlinarith [Real.sqrt_nonneg (a⁻¹ - u ^ 2)]
  let b : ℂ := ⟨u, v⟩
  have inv : a⁻¹ = a ^ 2 - a - 1 := by
    apply mul_left_cancel₀ hpos.ne'; rw [mul_inv_cancel₀ hpos.ne']; linarith only [ha]
  have quad : b ^ 2 + ((a : ℂ) - 1) * b + (a⁻¹ : ℝ) = 0 := by
    apply Complex.ext <;> simp [b, pow_two, Complex.mul_re, Complex.mul_im] <;>
      dsimp [u] at hv ⊢ <;> nlinarith
  refine ⟨b, ?_, by change v ≠ 0; linarith, ?_⟩
  · rw [inv] at quad; push_cast at quad
    have h : (a : ℂ) ^ 3 = (a : ℂ) ^ 2 + a + 1 := by exact_mod_cast ha
    linear_combination (b - a) * quad + h
  · rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
    change 1 ≤ |2 * v|; rw [abs_of_nonneg (by linarith)]; linarith

example : ∃ a : ℝ, a ^ 3 = a ^ 2 + a + 1 ∧
    (∀ n : ℕ, 8 ≤ n → round (a * tribonacci n) = (tribonacci (n + 1) : ℤ)) ∧
    round (a * 5768) = 10609 := by
  let f := fun t : ℝ ↦ t ^ 3 - t ^ 2 - t - 1
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨a, ha, hz⟩ := intermediate_value_Icc (show (3 / 2 : ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Icc (f (3 / 2)) (f 2) by norm_num [f])
  have root : a ^ 3 = a ^ 2 + a + 1 := by dsimp [f] at hz; linarith
  obtain ⟨b, hb, hbi, hden⟩ := nonreal_root root ha.1 ha.2
  have nearest (n : ℕ) (hn : 8 ≤ n) : round (a * tribonacci n) = (tribonacci (n + 1) : ℤ) := by
    have err := abs_tribonacci_succ_sub_mul_lt a root b hb hbi n
    have ha₁ : 1 ≤ a := by linarith [ha.1]
    have hpow : a ^ (-(n : ℝ) / 2) ≤ a ^ (-(4 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le ha₁
      have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h4 : 4 ≤ a ^ 4 := by
      calc 4 ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
           _ ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha.1 _
    have hsmall : a ^ (-(4 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by linarith), show a ^ (4 : ℝ) = a ^ (4 : ℕ) from Real.rpow_natCast a 4,
        one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    have hden₀ : 0 < ‖b - (starRingEnd ℂ) b‖ := by linarith
    have hhalf : |(tribonacci (n + 1) : ℝ) - a * tribonacci n| < 1 / 2 :=
      err.trans_le ((div_le_iff₀ hden₀).mpr (by linarith))
    rw [round_eq_iff]; push_cast; rw [abs_lt] at hhalf
    exact ⟨by linarith, by linarith⟩
  refine ⟨a, root, nearest, ?_⟩
  have h := nearest 17 (by decide)
  norm_num [show tribonacci 17 = 5768 by decide, show tribonacci 18 = 10609 by decide] at h
  exact h
