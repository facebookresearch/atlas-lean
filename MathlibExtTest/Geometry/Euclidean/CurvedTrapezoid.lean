/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.CurvedTrapezoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the curved trapezoid and its critical arc -/

namespace MetaMathlibExt.Tests.CurvedTrapezoid

open MetaMathlibExt.YaoYao Metric Set

private theorem angle_lt : Real.pi / 4 < Real.pi / 3 := by linarith [Real.pi_pos]

-- The open region contains an interior point at the allowed lower endpoint of angles.
example : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ curvedTrapezoid (Real.pi / 4) := by
  have hy : (1 : ℝ) / 4 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, hy⟩⟩, ?_, ?_⟩ <;>
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm] <;>
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private theorem right_endpoint : (1 : ℂ) ∈ criticalArc (Real.pi / 4) :=
  ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩

example : (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ∈ criticalArc (Real.pi / 4) := by
  refine ⟨Real.pi / 4, ⟨by positivity, le_rfl⟩, ?_⟩
  apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]

example : (1 : ℂ) ∈ frontier (curvedTrapezoid (Real.pi / 4)) :=
  criticalArc_subset_frontier le_rfl angle_lt right_endpoint

example : (1 : ℂ) ∉ curvedTrapezoid (Real.pi / 4) := fun h =>
  (lt_irrefl (1 : ℝ)) h.1.1.2

-- Translating by 2 sends the original endpoint 1 to 3, on the new boundary.
example : (3 : ℂ) ∈ frontier ((IsometryEquiv.addRight (2 : ℂ)).toDilationEquiv ''
    curvedTrapezoid (Real.pi / 4)) := by
  apply criticalArcImage_subset_frontier le_rfl angle_lt
  refine ⟨1, right_endpoint, ?_⟩
  simp only [IsometryEquiv.toDilationEquiv_apply, IsometryEquiv.addRight_apply]
  norm_num

end MetaMathlibExt.Tests.CurvedTrapezoid
