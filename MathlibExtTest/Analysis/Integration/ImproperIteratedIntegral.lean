/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ImproperIteratedIntegral

open ImproperIteratedIntegral Set Filter MeasureTheory
open scoped Topology Real

-- At the corner the kernel is zero, but the two axis sections have opposite signs.
example : cornerKernel 0 0 = 0 ∧ cornerKernel 1 0 = 1 ∧ cornerKernel 0 1 = -1 := by
  norm_num [cornerKernel]

example : (∫ y in (0 : ℝ)..1, cornerKernel 1 y) = 1 / 2 ∧
    (∫ x in (0 : ℝ)..1, cornerKernel x 1) = -(1 / 2) := by
  have H := section_integrals (s := 1) one_ne_zero
  norm_num at H ⊢
  exact H

-- The difference of the two truncated integrals tends to a nonzero value.
example : Tendsto (fun a : ℝ => (∫ x in a..1, ∫ y in (0 : ℝ)..1, cornerKernel x y) -
    (∫ y in a..1, ∫ x in (0 : ℝ)..1, cornerKernel x y)) (𝓝[>] 0) (𝓝 (π / 2)) := by
  obtain ⟨hx, hy⟩ := improper_iterated_integral_limits
  rw [show π / 2 = π / 4 - -(π / 4) by ring]
  exact hy.sub hx

-- Removing the singular corner, a null set, still does not give an integrable kernel.
example : ¬IntegrableOn (Function.uncurry cornerKernel)
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ {(0, 0)}) := by
  intro h
  have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by simp [Measure.volume_eq_prod]
  apply not_integrableOn_unit_square
  rwa [IntegrableOn, Measure.restrict_congr_set (sdiff_null_ae_eq_self h0)] at h

example (h : Integrable (Function.uncurry cornerKernel)) : False :=
  not_integrableOn_unit_square h.integrableOn
