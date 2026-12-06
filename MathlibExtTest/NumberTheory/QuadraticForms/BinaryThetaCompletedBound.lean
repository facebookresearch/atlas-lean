/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaCompletedBound

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.BinaryThetaCompletedBound`. -/

open MetaMathlibExt

namespace BinaryThetaCompletedBoundTest

#check @exists_norm_binaryThetaFEPair_Λ₀_le

/-- The bound is uniform in `Im s`: on the critical line `Re s = 1/2`, for `Im w ≥ 1`. -/
example : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ (w : ℂ) (hw : 0 < w.im), 1 ≤ w.im → ∀ t : ℝ,
    ‖(binaryThetaFEPair w hw).Λ₀ (1 / 2 + t * Complex.I)‖ ≤ C * w.im ^ A := by
  obtain ⟨C, A, hC, hA, h⟩ := exists_norm_binaryThetaFEPair_Λ₀_le (1 / 2) (1 / 2) one_pos
  exact ⟨C, A, hC, hA, fun w hw hy t => h w hw hy _ (by simp) (by simp)⟩

/-- `Θ_{z+1} = Θ_z`. -/
example (z : ℂ) (t : ℝ) : binaryTheta (z + (1 : ℤ)) t = binaryTheta z t :=
  BinaryThetaCompleted.binaryTheta_add_intCast z 1 t

end BinaryThetaCompletedBoundTest
