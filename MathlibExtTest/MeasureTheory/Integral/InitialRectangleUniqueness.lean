/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.InitialRectangleUniqueness

open Set Filter MeasureTheory MeasurableSpace
open scoped unitInterval

-- On a two-point space, testing all measurable sets recovers the density at a Dirac atom.
example (f g : Bool → ℝ) (h : ∀ s : Set Bool, MeasurableSet s →
    (∫ x in s, f x ∂Measure.dirac true) = ∫ x in s, g x ∂Measure.dirac true) : f true = g true := by
  have he := (ae_eq_iff_setIntegral_eq_on_generating_piSystem generateFrom_measurableSet.symm
    isPiSystem_measurableSet MeasurableSet.univ (integrable_dirac (by simp))
    (integrable_dirac (by simp))).mpr h
  simpa [EventuallyEq] using he

-- Forward direction: equal densities under a point mass agree on any set of the generating family.
example (f g : Bool → ℝ) (h : f true = g true) (s : Set Bool) :
    (∫ x in s, f x ∂Measure.dirac true) = ∫ x in s, g x ∂Measure.dirac true := by
  apply (ae_eq_iff_setIntegral_eq_on_generating_piSystem generateFrom_measurableSet.symm
    isPiSystem_measurableSet MeasurableSet.univ (integrable_dirac (by simp))
    (integrable_dirac (by simp))).mp (by simpa [EventuallyEq] using h) s MeasurableSet.of_discrete

-- No product assumption is needed for the rectangle iff, including when the reference is atomic.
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
