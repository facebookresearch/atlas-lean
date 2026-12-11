/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.DiagonalStripIntegrals

open MeasureTheory Set

-- At x=0 the lower endpoints are included and the upper endpoints are excluded.
example : diagonalStripDifference 0 0 = 1 ∧ diagonalStripDifference 0 1 = -1 ∧
    diagonalStripDifference 0 2 = 0 := by
  norm_num [diagonalStripDifference, indicator_apply, mem_Ico]

-- The region where the integrand is negative is a measurable subset of the plane.
example : MeasurableSet {p : ℝ × ℝ | diagonalStripDifference p.1 p.2 < 0} :=
  measurableSet_lt measurable_diagonalStripDifference measurable_const

-- A zero row integral here is genuine cancellation between integrable pieces.
example : Integrable (diagonalStripDifference 5) ∧ (∫ y, diagonalStripDifference 5 y) = 0 :=
  diagonalStripDifference_sections.1 5

-- The horizontal integral reaches the tent's peak at 1 and returns to zero at 2.
example : (∫ x, diagonalStripDifference x 1) = 1 ∧ (∫ x, diagonalStripDifference x 2) = 0 := by
  constructor
  · simpa [indicator_apply, mem_Ioc] using (diagonalStripDifference_sections.2 1).2
  · simpa [indicator_apply, mem_Ioc] using (diagonalStripDifference_sections.2 2).2

-- Each order has a finite iterated integral, but their difference is one.
example : (∫ y : ℝ, ∫ x : ℝ, diagonalStripDifference x y) -
    (∫ x : ℝ, ∫ y : ℝ, diagonalStripDifference x y) = 1 := by
  obtain ⟨hr, hc, _⟩ := diagonalStripDifference_iterated
  rw [hr, hc, sub_zero]

-- Joint Borel measurability alone does not give product integrability.
example : Measurable (Function.uncurry diagonalStripDifference) ∧
    ¬Integrable (Function.uncurry diagonalStripDifference) (volume.prod volume) :=
  ⟨measurable_diagonalStripDifference, diagonalStripDifference_iterated.2.2⟩
