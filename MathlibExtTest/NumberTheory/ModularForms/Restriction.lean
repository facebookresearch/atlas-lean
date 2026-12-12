/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction

/-! Tests for the restriction `Function.resToImagAxis` of a function on `ℍ` to the imaginary
axis. -/

open MathlibExt.ImaginaryAxis
open scoped ModularForm MatrixGroups UpperHalfPlane

-- On `t > 0` the restriction evaluates at `I * t`, and it is `0` on `t ≤ 0`.
example (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    F.resToImagAxis t = F ⟨Complex.I * t, by simp [ht]⟩ := by
  simp [Function.resToImagAxis, ht]

example (F : ℍ → ℂ) {t : ℝ} (ht : t ≤ 0) : F.resToImagAxis t = 0 := by
  simp [Function.resToImagAxis, not_lt.2 ht]

example (c : ℂ) {t : ℝ} (ht : 0 < t) : (fun _ : ℍ ↦ c).resToImagAxis t = c := by
  simp [Function.resToImagAxis, ht]

-- The weight-2 slash of the constant function `1` by `S` is `z ↦ z⁻²`, which on the
-- imaginary axis is `t ↦ -t⁻²`.
example {t : ℝ} (ht : 0 < t) :
    ((fun _ : ℍ ↦ (1 : ℂ)) ∣[(2 : ℤ)] ModularGroup.S).resToImagAxis t = -((t : ℂ) ^ 2)⁻¹ := by
  rw [resToImagAxis_slash_S _ 2 ht]
  simp [Function.resToImagAxis, ht, zpow_neg]

-- Reality and positivity on the imaginary axis are closed under the ring operations.
example {F G : ℍ → ℂ} (hF : ResToImagAxis.Pos F) (hG : ResToImagAxis.Pos G) :
    ResToImagAxis.Pos (F * G + (2 : ℝ) • F) :=
  (hF.mul hG).add (hF.smul two_pos)
