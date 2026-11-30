/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Monotone ratios of integrals

If `f / g` is antitone on `(0, b]`, with `g > 0` there and `f`, `g` continuous on `[0, b]`, then the
ratio of primitives `R ↦ (∫ t in 0..R, f t) / (∫ t in 0..R, g t)` is antitone on `(0, b]`
(`antitoneOn_integral_div_integral`). This is the integration step of the Bishop–Gromov volume
comparison, where `f` is a density and `g` the density of a model space; there the hypothesis is
the monotonicity of `f / g`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Theorem 11.19 (the
  integration step of its proof).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

/-- **Monotone ratio of integrals.** Let `f, g : ℝ → ℝ` be continuous on `[0, b]`, with `g > 0` on
`(0, b]` and `f / g` antitone on `(0, b]`. Then `R ↦ (∫ t in 0..R, f t) / (∫ t in 0..R, g t)` is
antitone on `(0, b]`. -/
theorem antitoneOn_integral_div_integral {f g : ℝ → ℝ} {b : ℝ} (hf : ContinuousOn f (Icc 0 b))
    (hg : ContinuousOn g (Icc 0 b)) (hgpos : ∀ t ∈ Ioc 0 b, 0 < g t)
    (hfg : AntitoneOn (fun t ↦ f t / g t) (Ioc 0 b)) :
    AntitoneOn (fun R ↦ (∫ t in 0..R, f t) / (∫ t in 0..R, g t)) (Ioc 0 b) := by
  have hint : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 b) → ∀ {a c : ℝ}, a ∈ Icc 0 b → c ∈ Icc 0 b →
      IntervalIntegrable φ volume a c := fun hφ a c ha hc ↦
    (hφ.mono (uIcc_subset_Icc ha hc)).intervalIntegrable
  intro R₁ hR₁ R₂ hR₂ hR
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hR₁.1.le.trans hR₁.2⟩
  have hR₁' : R₁ ∈ Icc 0 b := Ioc_subset_Icc_self hR₁
  have hR₂' : R₂ ∈ Icc 0 b := Ioc_subset_Icc_self hR₂
  set c := f R₁ / g R₁
  have hgR₁ := hgpos R₁ hR₁
  -- `f ≥ c g` on `(0, R₁)` and `f ≤ c g` on `(R₁, R₂)`
  have hlow : ∀ t ∈ Ioo 0 R₁, c * g t ≤ f t := fun t ht ↦ by
    have htb : t ∈ Ioc 0 b := ⟨ht.1, ht.2.le.trans hR₁.2⟩
    have h := hfg htb hR₁ ht.2.le
    rwa [le_div_iff₀ (hgpos t htb)] at h
  have hupp : ∀ t ∈ Ioo R₁ R₂, f t ≤ c * g t := fun t ht ↦ by
    have htb : t ∈ Ioc 0 b := ⟨hR₁.1.trans ht.1, ht.2.le.trans hR₂.2⟩
    have h := hfg hR₁ htb ht.1.le
    rwa [div_le_iff₀ (hgpos t htb)] at h
  set F₁ := ∫ t in 0..R₁, f t
  set G₁ := ∫ t in 0..R₁, g t
  have hG₁ : 0 < G₁ := intervalIntegral_pos_of_pos_on (hint hg h0 hR₁')
    (fun t ht ↦ hgpos t ⟨ht.1, ht.2.le.trans hR₁.2⟩) hR₁.1
  have hG₂ : 0 < ∫ t in 0..R₂, g t := intervalIntegral_pos_of_pos_on (hint hg h0 hR₂')
    (fun t ht ↦ hgpos t ⟨ht.1, ht.2.le.trans hR₂.2⟩) hR₂.1
  have hF₁ : c * G₁ ≤ F₁ := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on_of_le_Ioo hR₁.1.le ((hint hg h0 hR₁').const_mul c) (hint hf h0 hR₁')
      hlow
  have hFG : (∫ t in R₁..R₂, f t) ≤ c * ∫ t in R₁..R₂, g t := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on_of_le_Ioo hR (hint hf hR₁' hR₂') ((hint hg hR₁' hR₂').const_mul c) hupp
  have hG₁₂ : 0 ≤ ∫ t in R₁..R₂, g t := integral_nonneg hR fun t ht ↦
    (hgpos t ⟨hR₁.1.trans_le ht.1, ht.2.trans hR₂.2⟩).le
  have hF₂ : (∫ t in 0..R₂, f t) = F₁ + ∫ t in R₁..R₂, f t :=
    (integral_add_adjacent_intervals (hint hf h0 hR₁') (hint hf hR₁' hR₂')).symm
  have hG₂' : (∫ t in 0..R₂, g t) = G₁ + ∫ t in R₁..R₂, g t :=
    (integral_add_adjacent_intervals (hint hg h0 hR₁') (hint hg hR₁' hR₂')).symm
  change (∫ t in 0..R₂, f t) / (∫ t in 0..R₂, g t) ≤ F₁ / G₁
  rw [div_le_div_iff₀ hG₂ hG₁, hF₂, hG₂']
  nlinarith [mul_le_mul_of_nonneg_left hFG hG₁.le, mul_le_mul_of_nonneg_right hF₁ hG₁₂]
