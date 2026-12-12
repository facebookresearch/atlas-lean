/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.PrescribedSymmetricDensity

open MeasureTheory Set Filter
open scoped Topology Pointwise

-- Density one third: at radius 1/100 the occupied fraction is strictly between 1/4 and 1/2.
example : ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (-1) 1 ∧ -E = E ∧
    let p := volume.real (E ∩ Icc (-(1 / 100)) (1 / 100)) / (2 * (1 / 100))
    1 / 4 < p ∧ p < 1 / 2 := by
  obtain ⟨E, hE, hs, he, hb, _⟩ := exists_symmetric_borel_set_prescribed_density
    (α := 1 / 3) (by constructor <;> norm_num)
  have H := abs_le.mp (hb (1 / 100) (by constructor <;> norm_num))
  refine ⟨E, hE, hs, he, ?_⟩
  dsimp only; constructor <;> linarith [H.1, H.2]

-- The two endpoint densities are included, with right-hand limits at zero.
example : ∃ E : Set ℝ, -E = E ∧
    Tendsto (fun r : ℝ ↦ volume.real (E ∩ Icc (-r) r) / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨E, _, _, he, _, ht⟩ := exists_symmetric_borel_set_prescribed_density
    (α := 0) (by constructor <;> norm_num)
  exact ⟨E, he, ht⟩

example : ∃ E : Set ℝ, MeasurableSet E ∧ -E = E ∧
    Tendsto (fun r : ℝ ↦ volume.real (E ∩ Icc (-r) r) / (2 * r)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨E, hm, _, he, _, ht⟩ := exists_symmetric_borel_set_prescribed_density
    (α := 1) (by constructor <;> norm_num)
  exact ⟨E, hm, he, ht⟩
