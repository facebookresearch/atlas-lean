/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.InitialRectangleUniqueness

open Set Filter MeasureTheory
open scoped unitInterval

-- The rectangle criterion applies to a law concentrated on the diagonal and to pairs of values.
example (f g : I × I → ℝ × ℝ) (μ : Measure I)
    (hf : Integrable f (μ.map fun x ↦ (x, x))) (hg : Integrable g (μ.map fun x ↦ (x, x)))
    (h : ∀ a b : I, (∫ z in Iic a ×ˢ Iic b, f z ∂(μ.map fun x ↦ (x, x))) =
      ∫ z in Iic a ×ˢ Iic b, g z ∂(μ.map fun x ↦ (x, x))) :
    f =ᵐ[μ.map fun x ↦ (x, x)] g := (ae_eq_iff_setIntegral_eq_initial_rectangles hf hg).mpr h

-- With explicit closed intervals the iterated-integral hypothesis has the textbook endpoints.
example (f : I × I → ℝ) (hf : Integrable f (volume.prod volume))
    (h : ∀ a b : I, (∫ x in Icc 0 a, ∫ y in Icc 0 b, f (x, y)) = 0) :
    f =ᵐ[volume.prod volume] 0 := by
  have e (a : I) : Icc 0 a = Iic a := ext fun x ↦ and_iff_right x.property.1
  exact ae_eq_zero_of_integral_initial_rectangles hf fun a b ↦ by simpa only [e] using h a b

-- At a point mass the two-sided criterion recovers equality at the atom.
example (p : I × I) (f g : I × I → ℝ) : f p = g p ↔ ∀ a b : I,
    (∫ z in Iic a ×ˢ Iic b, f z ∂Measure.dirac p) =
      ∫ z in Iic a ×ˢ Iic b, g z ∂Measure.dirac p := by
  simpa [EventuallyEq] using (ae_eq_iff_setIntegral_eq_initial_rectangles
    (μ := Measure.dirac p) (f := f) (g := g) (integrable_dirac (by simp))
    (integrable_dirac (by simp)))

-- Equivalently, every integrable real function that is not a.e. zero has a detecting rectangle.
example (f : I × I → ℝ) (hf : Integrable f (volume.prod volume))
    (hn : ¬f =ᵐ[volume.prod volume] 0) :
    ∃ a b : I, (∫ x in Iic a, ∫ y in Iic b, f (x, y)) ≠ 0 := by
  by_contra! h
  exact hn (ae_eq_zero_of_integral_initial_rectangles hf h)
