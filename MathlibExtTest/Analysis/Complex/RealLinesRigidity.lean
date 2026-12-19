/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.RealLinesRigidity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith

open Set Function Filter Complex
open scoped Topology ComplexConjugate

-- Jiří Lebl, Basic Analysis II, v6.3, §11.3, Exercise 11.3.10, p. 162. Reality on a nonempty
-- real interval propagates over the real axis. The two-direction classification is separate.
example {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℝ} (hab : a < b)
    (hr : ∀ x ∈ Ioo a b, (f (x : ℂ)).im = 0) : ∀ x : ℝ, (f (x : ℂ)).im = 0 := by
  let F := conj ∘ f ∘ conj
  have hF : Differentiable ℂ F := fun z => differentiableAt_conj_conj_iff.mpr (hf (conj z))
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hmap : Tendsto ofReal (𝓝[≠] c) (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ c)
    exact fun h => ht (ofReal_inj.mp h)
  have hnear : ∀ᶠ t in 𝓝[≠] c, t ∈ Ioo a b := nhdsWithin_le_nhds (Ioo_mem_nhds hac hcb)
  have he : ∃ᶠ z in 𝓝[≠] (c : ℂ), F z = f z := by
    apply hmap.frequently
    apply Eventually.frequently
    filter_upwards [hnear] with t ht
    simpa only [F, comp_apply, conj_ofReal] using conj_eq_iff_im.mpr (hr t ht)
  have hFa : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  have hall := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hFa
    (fun z _ => hf.analyticAt z) isPreconnected_univ (mem_univ _) he
  intro x
  apply conj_eq_iff_im.mp
  simpa only [F, comp_apply, conj_ofReal] using hall (mem_univ (x : ℂ))

-- Perpendicular axes allow nonconstant functions: the common exponent 2 works, including at 0.
example : ∃ f : ℂ → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ (∃ z, f z ≠ f 0) ∧
    ∀ u ∈ ({1, I, 0} : Set ℂ), ∀ t : ℝ, (f (u * t)).im = 0 := by
  apply (exists_nonconstant_entire_real_on_lines_iff _ (by simp)).mpr
  refine ⟨2, by decide, ?_⟩
  intro u hu; simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl <;> simp

-- A rational angle that is not a right angle also permits a nonconstant witness.
example : ∃ f : ℂ → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ (∃ z, f z ≠ f 0) ∧
    ∀ u ∈ ({1, exp (((Real.pi / 3 : ℝ) : ℂ) * I)} : Set ℂ), ∀ t : ℝ, (f (u * t)).im = 0 := by
  apply (exists_nonconstant_entire_real_on_two_lines_iff (Real.pi / 3)).mpr
  rw [show Real.pi / 3 / Real.pi = ((1 / 3 : ℚ) : ℝ) by push_cast; field_simp]
  exact Rat.not_irrational _

-- An irrational angle forces every entire solution to be constant, not just polynomial ones.
example {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (hr : ∀ u ∈ ({1, exp (((Real.sqrt 2 * Real.pi : ℝ) : ℂ) * I)} : Set ℂ),
      ∀ t : ℝ, (f (u * t)).im = 0) (z : ℂ) : f z = f 0 := by
  by_contra h
  have hrat := (exists_nonconstant_entire_real_on_two_lines_iff (Real.sqrt 2 * Real.pi)).mp
    ⟨f, hf, ⟨z, h⟩, hr⟩
  apply hrat; simpa only [mul_div_cancel_right₀ _ Real.pi_ne_zero] using irrational_sqrt_two

-- Rational directions individually need not admit a *common* exponent. For any proposed n>0,
-- the member at angle π/(n+1) has nth power strictly in the open upper half-plane.
example : let u (k : ℕ) := exp (((Real.pi / (k + 1 : ℝ) : ℝ) : ℂ) * I)
    ¬ ∃ f : ℂ → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ (∃ z, f z ≠ f 0) ∧
      ∀ v ∈ insert 1 (range u), ∀ t : ℝ, (f (v * t)).im = 0 := by
  intro u h
  obtain ⟨n, hn, hall⟩ := (exists_nonconstant_entire_real_on_lines_iff _ (mem_insert _ _)).mp h
  have he := hall (u n) (mem_insert_of_mem _ (mem_range_self n))
  let θ := Real.pi / (n + 1 : ℝ)
  have heq : u n ^ n = exp (((↑n * θ : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul]; dsimp [u, θ]; push_cast; congr 1; ring
  rw [heq, exp_mul_I, ← ofReal_cos, ← ofReal_sin, add_im, ofReal_im, zero_add, mul_I_im,
    ofReal_re] at he
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) ?_).ne' he
  dsimp [θ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
