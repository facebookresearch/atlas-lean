/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Optimization.MaxDiCutPerArcBound
import Mathlib.Tactic.NormNum

/-! # Tests for the MAX-DICUT per-arc bound -/

open MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

-- The reference and tail coincide and the head is their antipode: score one.
example : beta ≤ 1 := by
  have h := beta_mul_arcScore_le (1 : ℝ) 1 (-1) (by simp) (by simp) (by simp)
  norm_num [Real.inner_apply, arcScore, Real.arccos_one] at h
  exact h

-- Coincident tail and head give a zero-score loop, with angle perimeter `2 * π`.
example : beta * arcScore 1 1 1 ≤ 0 := by
  have h := beta_mul_arcScore_le (1 : ℝ) 1 1 (by simp) (by simp) (by simp)
  norm_num [Real.inner_apply, Real.arccos_one, Real.arccos_neg_one] at h
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  convert h using 1
  field_simp
  ring

private noncomputable def e (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private theorem norm_e {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖e x y‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h]

private theorem inner_e (a b c d : ℝ) : inner ℝ (e a b) (e c d) = a * c + b * d := by
  simp [e, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

-- Three coplanar signed vectors at 120° have score `-1/8` and zero angle bound.
example : beta * (-1 / 8) ≤ 0 := by
  let s : ℝ := Real.sqrt 3 / 2
  have hs : s ^ 2 = 3 / 4 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have h := beta_mul_arcScore_le (e 1 0) (e (-1 / 2) s) (e (1 / 2) s)
    (norm_e (by norm_num)) (norm_e (by norm_num [hs])) (norm_e (by norm_num [hs]))
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring, Real.cos_two_mul,
      Real.cos_pi_div_three]
    norm_num
  have ha : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    rw [← hcos, Real.arccos_cos] <;> linarith [Real.pi_pos]
  simp only [inner_e, one_mul, zero_mul, add_zero, ← pow_two, hs] at h
  norm_num at h
  rw [ha] at h
  have hz : 1 - (2 * Real.pi / 3 + 2 * Real.pi / 3 + 2 * Real.pi / 3) /
      (2 * Real.pi) = 0 := by field_simp; ring
  rw [hz] at h
  have hscore : arcScore (-(1 / 2)) (1 / 2) (1 / 2) = -1 / 8 := by norm_num [arcScore]
  rw [hscore] at h
  exact h
