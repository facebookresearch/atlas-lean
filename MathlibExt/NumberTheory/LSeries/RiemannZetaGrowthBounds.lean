/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
public import Mathlib.Analysis.Complex.Liouville

/-!
# Polynomial bounds for the Riemann zeta function and its derivative in vertical strips

In a vertical strip `σ₀ ≤ Re s ≤ σ₁` with `σ₀ > 0`, away from the real axis, `|ζ(s)|` is at most a
constant times `|Im s|`; in a strip `1 ≤ Re s ≤ σ₁`, so is `|ζ'(s)|`, by Cauchy's estimate.

## Main results

* `MetaMathlibExt.exists_norm_riemannZeta_le_rpow`.
* `MetaMathlibExt.exists_norm_deriv_riemannZeta_le_rpow`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Metric

/-- **A polynomial bound for `ζ` in vertical strips.** For real `σ₀ > 0` and `σ₁` there are
`C, A ≥ 0` with `|ζ(s)| ≤ C |Im s|^A` for every `s` with `σ₀ ≤ Re s ≤ σ₁` and `|Im s| ≥ 1`.

Source: the bound `|ζ(s)| ≤ 1/|s - 1| + 1 + |s|/Re s` for `Re s > 0`
(`norm_riemannZeta_le_of_re_pos`), which comes from
`ζ(s) = 1/(s - 1) + 1 - s ∫_1^∞ {x} x^{-s-1} dx`; recomputed. -/
theorem exists_norm_riemannZeta_le_rpow {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ₁ : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A := by
  refine ⟨2 + (|σ₁| + 1) / σ₀, 1, by positivity, zero_le_one, fun s h0 h1 him => ?_⟩
  have hre : 0 < s.re := hσ₀.trans_le h0
  have hs1 : s ≠ 1 := fun h => by rw [h] at him; norm_num at him
  rw [Real.rpow_one]
  have h1' : 1 / ‖s - 1‖ ≤ 1 := by
    rw [div_le_one (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
    exact him.trans (by simpa using abs_im_le_norm (s - 1))
  have hnorm : ‖s‖ ≤ |σ₁| + |s.im| :=
    (norm_le_abs_re_add_abs_im s).trans (by
      have := (abs_of_pos hre).le.trans (h1.trans (le_abs_self σ₁))
      linarith)
  have h2 : ‖s‖ / s.re ≤ (|σ₁| + 1) / σ₀ * |s.im| := by
    calc ‖s‖ / s.re ≤ (|σ₁| + |s.im|) / σ₀ :=
          div_le_div₀ (by positivity) hnorm hσ₀ h0
      _ ≤ (|σ₁| + 1) * |s.im| / σ₀ := by
          gcongr; nlinarith [abs_nonneg σ₁]
      _ = (|σ₁| + 1) / σ₀ * |s.im| := by ring
  calc ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := norm_riemannZeta_le_of_re_pos hre hs1
    _ ≤ 2 + (|σ₁| + 1) / σ₀ * |s.im| := by linarith
    _ ≤ (2 + (|σ₁| + 1) / σ₀) * |s.im| := by nlinarith [abs_nonneg s.im]

/-- **A polynomial bound for `ζ'` in vertical strips.** For real `σ₁` there are `C, A ≥ 0` with
`|ζ'(s)| ≤ C |Im s|^A` for every `s` with `1 ≤ Re s ≤ σ₁` and `|Im s| ≥ 2`.

Source: Cauchy's estimate on the circle of radius `1/2` around `s`, with
`exists_norm_riemannZeta_le_rpow` on the strip `1/2 ≤ Re s ≤ σ₁ + 1/2`. -/
theorem exists_norm_deriv_riemannZeta_le_rpow (σ₁ : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ σ₁ → 2 ≤ |s.im| →
      ‖deriv riemannZeta s‖ ≤ C * |s.im| ^ A := by
  obtain ⟨C₁, A₁, hC₁, hA₁, h⟩ := exists_norm_riemannZeta_le_rpow (σ₀ := 1 / 2) (by norm_num)
    (σ₁ + 1 / 2)
  refine ⟨4 * C₁ * 2 ^ A₁, A₁, by positivity, hA₁, fun s h0 h1 him => ?_⟩
  -- every point within `1/2` of `s` lies in the strip and away from the real axis
  have hnear : ∀ z : ℂ, ‖z - s‖ ≤ 1 / 2 →
      1 / 2 ≤ z.re ∧ z.re ≤ σ₁ + 1 / 2 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ 2 * |s.im| := by
    intro z hz
    have hre := (abs_le.1 ((abs_re_le_norm (z - s)).trans hz))
    have him' := (abs_le.1 ((abs_im_le_norm (z - s)).trans hz))
    simp only [sub_re, sub_im] at hre him'
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub s.im z.im
      rw [abs_sub_comm] at this
      have : |z.im - s.im| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [abs_sub_abs_le_abs_sub s.im z.im, abs_sub_comm s.im z.im]
    · have : |z.im - s.im| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [abs_sub_abs_le_abs_sub z.im s.im]
  have hne : ∀ z : ℂ, ‖z - s‖ ≤ 1 / 2 → z ≠ 1 := fun z hz h1z => by
    have := (hnear z hz).2.2.1
    rw [h1z] at this
    norm_num at this
  have hdiff : DiffContOnCl ℂ riemannZeta (ball s (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball s (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_closedBall, dist_eq_norm] at hz
    exact (differentiableAt_riemannZeta (hne z hz)).differentiableWithinAt
  have hbound : ∀ z ∈ sphere s (1 / 2), ‖riemannZeta z‖ ≤ C₁ * 2 ^ A₁ * |s.im| ^ A₁ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hnear z hz.le
    calc ‖riemannZeta z‖ ≤ C₁ * |z.im| ^ A₁ := h z hz1 hz2 hz3
      _ ≤ C₁ * (2 * |s.im|) ^ A₁ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hz4 hA₁) hC₁
      _ = C₁ * 2 ^ A₁ * |s.im| ^ A₁ := by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]; ring
  calc ‖deriv riemannZeta s‖ ≤ C₁ * 2 ^ A₁ * |s.im| ^ A₁ / (1 / 2) :=
        norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hbound
    _ = 4 * C₁ * 2 ^ A₁ * |s.im| ^ A₁ / 2 := by ring
    _ ≤ 4 * C₁ * 2 ^ A₁ * |s.im| ^ A₁ := by
        have : 0 ≤ 4 * C₁ * 2 ^ A₁ * |s.im| ^ A₁ := by positivity
        linarith

end MetaMathlibExt
