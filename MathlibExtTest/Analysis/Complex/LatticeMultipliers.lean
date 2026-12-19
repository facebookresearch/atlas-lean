/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LatticeMultipliers
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

open Set Complex Filter Function
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §11.3, Exercise 11.3.8, p. 162. The real slice of
-- an open connected domain supplies an accumulation point for the analytic identity theorem.
example {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hne : ∃ x : ℝ, (x : ℂ) ∈ U)
    (hz : ∀ x : ℝ, (x : ℂ) ∈ U → f x = 0) : EqOn f 0 U := by
  obtain ⟨x,hx⟩ := hne
  apply hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hc.isPreconnected hx
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun y hy => fun he => hy (ofReal_injective he))
  apply ht.frequently
  have hn := (continuous_ofReal.continuousAt (x := x)).tendsto.eventually (ho.mem_nhds hx)
  exact ((hn.filter_mono nhdsWithin_le_nhds).mono (fun y hy => hz y hy)).frequently

private noncomputable def square : PeriodPair :=
  ⟨1, I, by simpa only [← coe_basisOneI] using basisOneI.linearIndependent⟩

-- Different gains determine the real AND imaginary parts of the exponent, with the minus
-- sign on the imaginary part coming from the period i. No complex phase data are supplied.
example {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1) :
    ((∀ z, ‖f (z + 1)‖ = Real.exp 2 * ‖f z‖) ∧ (∀ z, ‖f (z + I)‖ = Real.exp (-3) * ‖f z‖)) ↔
    ∀ z, f z = exp ((2 + 3*I)*z) := by
  change ((∀ z, ‖f (z + square.ω₁)‖ = _) ∧ (∀ z, ‖f (z + square.ω₂)‖ = _)) ↔ _
  rw [square.norm_translate_iff_exp hf (Real.exp_pos _) (Real.exp_pos _)]
  constructor
  · rintro ⟨c, hc, hd, H⟩
    have hre : c.re = 2 := by simpa [square] using hc
    have him : -c.im = -3 := by simpa [square] using hd
    have e : c = 2 + 3*I := by apply Complex.ext <;> simp <;> linarith
    simpa only [e, h0, one_mul] using H
  · intro H
    exact ⟨2 + 3*I, by simp [square], by norm_num [square, mul_re],
      by simpa only [h0, one_mul] using H⟩

-- With period one, the compatible multipliers for translation by i are positive real
-- numbers exp(−2πn), not arbitrary phases. The samples may accumulate at different points.
private abbrev feasible (b : ℂ) :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 1 ∧
    (∃ᶠ z in 𝓝[≠] (0:ℂ), f (z + 1) = f z) ∧ (∃ᶠ z in 𝓝[≠] (2:ℂ), f (z + I) = b * f z)

private lemma square_test (b : ℂ) (hb : b ≠ 0) : feasible b ↔
    ∃ n : ℤ, b = (Real.exp (-(n : ℝ) * (2 * Real.pi)) : ℂ) := by
  have e (n : ℤ) : (log (1:ℂ) + n * (2 * (Real.pi:ℂ) * I)) * I / 1 =
      ((-(n:ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [log_one, zero_add, div_one, ofReal_mul, ofReal_neg, ofReal_intCast, ofReal_ofNat]
    rw [mul_assoc, mul_assoc, I_mul_I]; ring
  simpa only [feasible, square, one_mul, e, ← ofReal_exp] using
    square.exists_translate_multipliers_iff (a := 1) (b := b) one_ne_zero hb 0 2

example : feasible (Real.exp (-(2 * Real.pi)) : ℂ) ∧ ¬ feasible (-1) := by
  constructor
  · apply (square_test _ (by exact_mod_cast (Real.exp_pos (-(2 * Real.pi))).ne')).mpr
    exact ⟨1, by simp⟩
  · intro H
    obtain ⟨n, hn⟩ := (square_test _ (by norm_num)).mp H
    have h := congrArg re hn
    simp only [neg_re, one_re, ofReal_re] at h
    linarith [Real.exp_pos (-(n : ℝ) * (2 * Real.pi))]
