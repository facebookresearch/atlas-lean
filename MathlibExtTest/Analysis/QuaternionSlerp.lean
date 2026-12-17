/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.QuaternionSlerp

open InnerProductGeometry Quaternion QuaternionRotation

-- Interpolating from a quaternion to itself stays at it, for every parameter.
example (q : ℍ) (t : ℝ) : slerp q q t = q := by
  simp [slerp]

-- Away from that case the endpoints are the two quaternions, whenever `sin θ ≠ 0`.
example {q₀ q₁ : ℍ} (h : q₁ ≠ q₀) (hs : Real.sin (angle q₀ q₁) ≠ 0) :
    slerp q₀ q₁ 0 = q₀ := by
  simp [slerp, h, hs]

example {q₀ q₁ : ℍ} (h : q₁ ≠ q₀) (hs : Real.sin (angle q₀ q₁) ≠ 0) :
    slerp q₀ q₁ 1 = q₁ := by
  simp [slerp, h, hs]

-- Halfway between `1` and `i`, at angle `π / 2`, slerp gives `(1 + i) / √2`, on the unit sphere,
-- and not the chord's midpoint `(1 + i) / 2`.
example : slerp 1 ⟨0, 1, 0, 0⟩ (1 / 2) = ⟨√2 / 2, √2 / 2, 0, 0⟩ := by
  have hne : (⟨0, 1, 0, 0⟩ : ℍ) ≠ 1 := by
    intro h
    simpa using congrArg (fun q : ℍ => q.re) h
  have ha : angle (1 : ℍ) ⟨0, 1, 0, 0⟩ = Real.pi / 2 := by
    rw [← inner_eq_zero_iff_angle_eq_pi_div_two, Quaternion.inner_def]
    simp
  have h4 : (1 - 1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 := by ring
  have h4' : (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 := by ring
  simp only [slerp, hne, ↓reduceIte, ha, h4, h4', Real.sin_pi_div_two, Real.sin_pi_div_four,
    div_one]
  ext <;> simp

-- At an antipodal pair the source leaves slerp undefined, and the formula gives `0`.
example {q : ℍ} (hq : q ≠ 0) (t : ℝ) : slerp q (-q) t = 0 := by
  have hne : -q ≠ q := by
    intro h
    apply hq
    have h2 : (2 : ℝ) • q = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel q
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  simp [slerp, hne, angle_neg_right, angle_self hq]
