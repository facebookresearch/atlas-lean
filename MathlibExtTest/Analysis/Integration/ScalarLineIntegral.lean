/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ScalarLineIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

open ScalarLineIntegral Set Function

-- A collapsed parameter interval contributes nothing, regardless of the curve or its weight.
example (γ w : ℝ → ℝ) : weighted w γ 3 3 = 0 := by simp [weighted]

-- A segment from 4 down to 1 has positive length three with constant unit weight.
example : weighted (fun _ : ℝ => 1) (AffineMap.lineMap (4 : ℝ) 1) 0 1 = 3 := by
  rw [weighted_segment]
  norm_num

-- Reverse the traversal of a quadratic curve. Unlike a one-form integral, this gains no minus sign.
example : weighted id ((fun t : ℝ => t ^ 2) ∘ (fun t => 1 - t)) 0 1 =
    weighted id (fun t : ℝ => t ^ 2) 0 1 := by
  have hb : BijOn (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) := by
    refine ⟨fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_, ?_⟩
    · intro x _ y _ hxy
      simpa using hxy
    · intro x hx
      exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩
  apply weighted_comp_of_bijOn zero_le_one zero_le_one _ _ _ hb (countable_singleton (1/2 : ℝ))
  exact fun t _ => ⟨(differentiableAt_const 1).sub differentiableAt_id,
    (differentiableAt_id.pow 2)⟩
