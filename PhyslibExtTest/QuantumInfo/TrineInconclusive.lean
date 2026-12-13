/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.TrineInconclusive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open PhyslibExt.QuantumInfo.TrineInconclusive
namespace PhyslibExtTest.QuantumInfo.TrineInconclusive

/-- A nondegenerate latitude with rational amplitudes and critical rate $7/25$. -/
private abbrev θ := Real.arcsin (3 / 5)
private lemma sin_lat : Real.sin θ = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
private lemma cos_lat : Real.cos θ = 4 / 5 := by
  rw [θ, Real.cos_arcsin]; apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
  norm_num
private lemma latitude : θ ≤ Real.pi / 4 := by
  rw [← Real.arcsin_sin (x := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  apply Real.arcsin_le_arcsin; rw [Real.sin_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
private lemma rational_value (Q : ℝ) (hQ : 0 ≤ Q) (hu : Q ≤ 1) :
    IsLeast (errors θ Q) (if Q ≤ 7 / 25 then
      (2 / 3) * (1 - Q - (3 / 5) * Real.sqrt ((4 / 5) ^ 2 - Q)) else (1 - Q) / 3) := by
  have h := minimum_error θ Q (Real.arcsin_nonneg.mpr (by norm_num)) latitude hQ hu
  have db : Real.cos (2 * θ) = 7 / 25 := by rw [Real.cos_two_mul, cos_lat]; norm_num
  rwa [sin_lat, cos_lat, db] at h

-- With no inconclusive responses this is the minimum-error trine measurement.
example : IsLeast (errors θ 0) (26 / 75) := by
  have h := rational_value 0 (by norm_num) (by norm_num)
  rw [ite_eq_left (by norm_num), sub_zero, sub_zero, Real.sqrt_sq (by norm_num)] at h
  convert h using 1; norm_num

-- Interior of the nonlinear branch: cos²θ − Q = 49/100.
example : IsLeast (errors θ (3 / 20)) (43 / 150) := by
  have root : Real.sqrt (((4 / 5 : ℝ) ^ 2) - 3 / 20) = 7 / 10 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  have h := rational_value (3 / 20) (by norm_num) (by norm_num)
  rw [ite_eq_left (by norm_num), root] at h; convert h using 1; norm_num

-- At the transition both branches give 6/25. Above it the error is exactly (1−Q)/3.
example : IsLeast (errors θ (7 / 25)) (6 / 25) := by
  have root : Real.sqrt (((4 / 5 : ℝ) ^ 2) - 7 / 25) = 3 / 5 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  have h := rational_value (7 / 25) (by norm_num) (by norm_num)
  rw [ite_eq_left le_rfl, root] at h; convert h using 1; norm_num
example : IsLeast (errors θ (1 / 2)) (1 / 6) := by
  have h := rational_value (1 / 2) (by norm_num) (by norm_num)
  rw [ite_eq_right (by norm_num)] at h; convert h using 1; norm_num

-- An equatorial trine has minimum error 1/3 when a guess must always be made.
example : IsLeast (errors (Real.pi / 4) 0) (1 / 3) := by
  have h := minimum_error (Real.pi / 4) 0 (by positivity) le_rfl le_rfl (by norm_num)
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, ite_eq_left le_rfl,
    sub_zero, sub_zero, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩),
    Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  convert h using 1; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

-- Coincident signals have error 2(1−Q)/3, including Q=1 without conditioning on a guess.
example (Q : ℝ) (lo : 0 ≤ Q) (hi : Q ≤ 1) : IsLeast (errors 0 Q) ((2 / 3) * (1 - Q)) := by
  simpa [Real.cos_zero, Real.sin_zero, hi] using minimum_error 0 Q le_rfl (by positivity) lo hi

end PhyslibExtTest.QuantumInfo.TrineInconclusive
