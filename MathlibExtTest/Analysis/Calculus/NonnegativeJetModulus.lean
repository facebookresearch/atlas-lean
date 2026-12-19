/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.NonnegativeJetModulus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open Set Real intervalIntegral
open scoped NNReal

-- Jiří Lebl, Basic Analysis I, v6.3, §4.1, Exercise 4.1.9, p. 160 asks for boundedness
-- of the derivative of a differentiable Lipschitz function. Its Lipschitz constant suffices.
example {f : ℝ → ℝ} (_hf : Differentiable ℝ f) {K : ℝ≥0} (hK : LipschitzWith K f) :
    ∃ C : ℝ, ∀ x, |deriv f x| ≤ C := ⟨K, fun _ => norm_deriv_le_of_lipschitz hK⟩

private def cap (r : ℝ) := min r 1

private lemma cap_small {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    (∫ x in 0..r, cap x) = r^2 / 2 := by
  calc (∫ x in 0..r, cap x) = ∫ x in 0..r, x := by
         apply integral_congr; intro x hx; rw [uIcc_of_le h] at hx
         exact min_eq_left (hx.2.trans h')
       _ = _ := by simp [integral_id]

private lemma cap_large {r : ℝ} (h : 1 ≤ r) : (∫ x in 0..r, cap x) = r - 1/2 := by
  have hc : Continuous cap := continuous_id.min continuous_const
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 r),
    cap_small zero_le_one le_rfl]
  have e : (∫ x in 1..r, cap x) = ∫ _ in (1:ℝ)..r, (1:ℝ) := by
    apply integral_congr; intro x hx; rw [uIcc_of_le h] at hx; exact min_eq_right hx.1
  rw [e, intervalIntegral.integral_const, smul_eq_mul]; ring

-- A bounded nonlinear modulus caps the slope no matter how large the initial height is.
-- At every allowed slope the minimum height is still attained, including |d|=1.
example (u d : ℝ) : (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, 0 ≤ f x) ∧ f 0 = u ∧
    deriv f 0 = d ∧ ∀ x y, |deriv f x - deriv f y| ≤ min |x-y| 1) ↔
    |d| ≤ 1 ∧ d^2 / 2 ≤ u := by
  have hsub (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) : cap (x+y) ≤ cap x + cap y := by
    simp only [cap, min_def]; split_ifs <;> linarith
  refine (exists_nonneg_deriv_modulus_iff (ω := cap) (by norm_num [cap])
    (continuous_id.min continuous_const).continuousOn (fun _ _ _ _ h => min_le_min_right 1 h)
    hsub u d).trans ?_
  constructor
  · intro H
    have hc : |d| ≤ 1 := by
      by_contra! hd
      let r := max 1 ((u+1) / (|d|-1))
      have hr : 1 ≤ r := le_max_left ..
      have e := H r (zero_le_one.trans hr); rw [cap_large hr] at e
      have b := (div_le_iff₀ (sub_pos.mpr hd)).mp (le_max_right 1 ((u+1) / (|d|-1)))
      change u + 1 ≤ r * (|d| - 1) at b; linarith
    have h := H |d| (abs_nonneg _); rw [cap_small (abs_nonneg _) hc] at h
    exact ⟨hc, by nlinarith [sq_abs d]⟩
  · rintro ⟨hd, hu⟩ r hr; rcases le_total r 1 with h | h
    · rw [cap_small hr h]; nlinarith [sq_nonneg (r - |d|), sq_abs d]
    · rw [cap_large h]; nlinarith [sq_nonneg (1 - |d|), sq_abs d,
        mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h)]

-- For a one-half Hölder derivative with constant one, even a negative slope of −2 requires
-- initial height 8/3, and the threshold is sufficient, not just necessary.
example (u : ℝ) : (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, 0 ≤ f x) ∧ f 0 = u ∧
    deriv f 0 = -2 ∧ ∀ x y, |deriv f x - deriv f y| ≤ |x-y| ^ (1/2:ℝ)) ↔ 8/3 ≤ u := by
  have H := exists_nonneg_deriv_holder_iff (α := 1/2) (K := 1) (by norm_num) (by norm_num)
    zero_lt_one u (-2)
  norm_num [Real.rpow_two] at H ⊢; exact H
