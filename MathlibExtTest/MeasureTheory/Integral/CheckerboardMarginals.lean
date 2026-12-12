/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.CheckerboardMarginals

open Set Filter MeasureTheory
open scoped unitInterval

-- The middle line belongs to the lower half: its color changes between bottom and top.
example (h : I) (hh : (h : ℝ) = 1 / 2) :
    unitSquareCheckerboard (h, 0) = 1 ∧ unitSquareCheckerboard (h, 1) = -1 := by
  norm_num [unitSquareCheckerboard, hh]

-- Cutting both axes at one half detects exactly a quarter unit of signed mass.
example (h : I) (hh : (h : ℝ) = 1 / 2) :
    (∫ x in Iic h, ∫ y in Iic h, unitSquareCheckerboard (x, y)) = 1 / 4 := by
  rw [integral_unitSquareCheckerboard_rectangle, hh]
  norm_num

-- The right edge case vanishes, even when the horizontal cutoff is arbitrary.
example (a : I) : (∫ x in Iic a, ∫ y in Iic (1 : I), unitSquareCheckerboard (x, y)) = 0 := by
  rw [integral_unitSquareCheckerboard_rectangle]
  simp

-- Both families of strip integrals can vanish without forcing a product-integrable density to be
-- almost everywhere zero. This is a test of the existential result, not just of the formula.
example : ¬∀ f : I × I → ℝ, Integrable f (volume.prod volume) →
    (∀ a : I, (∫ x in Iic a, ∫ y : I, f (x, y)) = 0) →
    (∀ b : I, (∫ x : I, ∫ y in Iic b, f (x, y)) = 0) → f =ᵐ[volume.prod volume] 0 := by
  obtain ⟨f, hi, hn, hx, hy⟩ := exists_integrable_nonzero_zero_marginal_rectangles
  exact fun hu ↦ hn (hu f hi hx hy)
