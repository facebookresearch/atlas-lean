/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.ComplexMeasureSmallSets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal NNReal

-- A vector measure dominated by a point mass has zero variation at the other Boolean point.
example (v : VectorMeasure Bool (ℝ × ℝ)) (hv : v ≪ᵥ (Measure.dirac true).toENNRealVectorMeasure) :
    v.variation {false} = 0 :=
  (v.absolutelyContinuous_iff_variation_ac _).mp hv (by simp)

-- Conversely, zero reference measure forces every measurable mass to vanish.
example (v : SignedMeasure Bool) (hv : v.variation ≪ (0 : Measure Bool)) : v {true} = 0 :=
  (v.absolutelyContinuous_iff_variation_ac _).mpr hv (by simp)

-- Componentwise absolute continuity controls the variation, including off the atom.
example (ν : ComplexMeasure Bool) (μ : Measure Bool)
    (hr : ν.re ≪ᵥ μ.toENNRealVectorMeasure) (hi : ν.im ≪ᵥ μ.toENNRealVectorMeasure)
    (hμ : μ {false} = 0) : ν.variation {false} = 0 := by
  have hiff : (ν.re ≪ᵥ μ.toENNRealVectorMeasure ∧ ν.im ≪ᵥ μ.toENNRealVectorMeasure) ↔
      ν.variation ≪ μ := (ν.absolutelyContinuous_variation_parts_tfae μ).out 3 2
  exact hiff.mp ⟨hr, hi⟩ hμ

example (ν : ComplexMeasure Bool) (μ : Measure Bool) (h : ν.variation ≪ μ) :
    ν.re ≪ᵥ μ.toENNRealVectorMeasure ∧ ν.im ≪ᵥ μ.toENNRealVectorMeasure :=
  ((ν.absolutelyContinuous_variation_parts_tfae μ).out 2 3).mp h

-- A single delta controls the variation for every measurable set at tolerance one half.
example (ν : ComplexMeasure ℝ) (hν : ν ≪ᵥ (volume : Measure ℝ).toENNRealVectorMeasure) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ E, MeasurableSet E → volume E < δ → ν.variation E < (1 / 2 : ℝ≥0) := by
  have h : ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ E, MeasurableSet E → volume E < δ → ν.variation E < ε :=
    ((ν.absolutelyContinuous_small_sets_tfae volume).out 1 3).mp hν
  exact h (1 / 2) (by norm_num)

-- The scalar-mass small-set test already forbids atoms for a Lebesgue-dominated complex measure.
example (ν : ComplexMeasure ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ E, MeasurableSet E → volume E < δ → ‖ν E‖ₑ < ε) : ν {(0 : ℝ)} = 0 := by
  have hν : ν ≪ᵥ (volume : Measure ℝ).toENNRealVectorMeasure :=
    ((ν.absolutelyContinuous_small_sets_tfae volume).out 2 1).mp h
  exact hν (by simp)
