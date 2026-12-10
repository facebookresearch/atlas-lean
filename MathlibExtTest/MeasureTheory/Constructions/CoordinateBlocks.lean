/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.CoordinateBlocks
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
open scoped ENNReal

private abbrev join (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) := Fin.append z.1 z.2

-- A pair of zeros gives a measurable singleton in the concatenated plane.
example : MeasurableSet (join '' {(0, 0)}) :=
  measurableSet_image_finAppend_iff.mpr (.singleton _)

-- Pull Borel measurability back from the concatenated plane to its two axes.
example {S : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))} (h : MeasurableSet (join '' S)) :
    MeasurableSet S := measurableSet_image_finAppend_iff.mp h

-- With a zero-dimensional first block, pushforward is still the usual line volume.
example : Measure.map (fun p : (Fin 0 → ℝ) × (Fin 1 → ℝ) ↦ Fin.append p.1 p.2) volume = volume :=
  (volumePreserving_finAppend ℝ 0 1).map_eq

-- Concatenation onto the plane preserves the outer measure even without measurability.
example (S : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) : volume (join '' S) = volume S :=
  volume_image_finAppend S

-- The degenerate two-block formula computes the integral of a constant on a point.
example : (∫⁻ _ : Fin 0 → ℝ, (3 : ℝ≥0∞)) =
    ∫⁻ _ : Fin 0 → ℝ, ∫⁻ _ : Fin 0 → ℝ, (3 : ℝ≥0∞) :=
  lintegral_finAppend (A := ℝ) 0 0 (f := fun _ ↦ 3) measurable_const
