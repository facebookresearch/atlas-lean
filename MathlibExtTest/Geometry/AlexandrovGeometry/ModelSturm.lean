/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AlexandrovGeometry.ModelSturm

/-!
# Tests for Sturm-type bounds and monotone ratios for the model sine
-/

@[expose] public section

open Set AlexandrovGeometry

namespace MathlibExtTest.Geometry.AlexandrovGeometry.ModelSturm

-- For `κ = 1` (the unit sphere), the lower bound by `sin`, for a general squared norm.
example {w ψ P E : ℝ → ℝ} (hw : ∀ s ∈ Ico 0 Real.pi, HasDerivAt w (2 * ψ s) s)
    (hψ : ∀ s ∈ Ico 0 Real.pi, HasDerivAt ψ (P s) s) (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0)
    (hwpos : ∀ s ∈ Ioo 0 Real.pi, 0 < w s) (hcs : ∀ s ∈ Ioo 0 Real.pi, ψ s ^ 2 ≤ w s * E s)
    (hP : ∀ s ∈ Ioo 0 Real.pi, E s - 1 * w s ≤ P s) (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    Real.sin t ^ 2 * P 0 ≤ w t := by
  have h := modelSin_sq_mul_le_of_energy_inequality (κ := 1) (fun _ ↦ by simp)
    (fun s hs ↦ hw s ⟨hs.1.le, hs.2⟩) (fun s hs ↦ hψ s ⟨hs.1.le, hs.2⟩)
    (hw 0 ⟨le_rfl, Real.pi_pos⟩).continuousAt.continuousWithinAt
    (hψ 0 ⟨le_rfl, Real.pi_pos⟩).hasDerivWithinAt hw0 hψ0 hwpos hcs hP t ht
  simpa [modelSin_of_pos one_pos] using h

-- For `κ = 0`, the upper bound by `t ^ 2 P (0)`.
example {w ψ P : ℝ → ℝ} (hw : ∀ s ∈ Ico 0 1, HasDerivAt w (2 * ψ s) s)
    (hψ : HasDerivAt ψ (P 0) 0) (hw0 : w 0 = 0) (hψ0 : ψ 0 = 0)
    (hA : ∀ s ∈ Ioo (0 : ℝ) 1, s * ψ s - w s ≤ 0) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    w t ≤ t ^ 2 * P 0 := by
  have hA' : ∀ s ∈ Ioo (0 : ℝ) 1, modelSin 0 s * ψ s - modelCos 0 s * w s ≤ 0 := fun s hs ↦ by
    simpa [modelSin_zero_left, modelCos_zero_left] using hA s hs
  have h := le_modelSin_sq_mul_of_mul_sub_mul_nonpos (κ := 0)
    (fun h ↦ absurd h (lt_irrefl 0)) (fun s hs ↦ hw s ⟨hs.1.le, hs.2⟩)
    (hw 0 ⟨le_rfl, one_pos⟩).continuousAt.continuousWithinAt hψ.hasDerivWithinAt hw0 hψ0 hA' t ht
  simpa [modelSin_zero_left] using h

-- The monotone-ratio lemma for `κ = 0` and `m = 2`, with the density `Θ (t) = t`.
example : AntitoneOn (fun R ↦ (∫ t in (0 : ℝ)..R, t) / (∫ t in (0 : ℝ)..R, modelSin 0 t ^ 2))
    (Ioc 0 1) :=
  antitoneOn_integral_div_integral_modelSin_pow 2 (fun h ↦ absurd h (lt_irrefl 0))
    continuousOn_id fun a ha c hc hac ↦ by
      simp only [modelSin_zero_left]
      rw [div_le_div_iff₀ (by have := hc.1; positivity) (by have := ha.1; positivity)]
      nlinarith [mul_nonneg (mul_pos ha.1 hc.1).le (sub_nonneg.mpr hac)]

end MathlibExtTest.Geometry.AlexandrovGeometry.ModelSturm
