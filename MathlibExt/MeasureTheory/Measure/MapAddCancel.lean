/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Pushforwards of finite measures related by an additive identity

If measures satisfy `μ₁ + μm = μ₂ + μp` with `μ₂` and `μm` finite, then for measurable `f` the
pushforwards of `μ₁`, `μ₂` agree if and only if those of `μp`, `μm` agree.

## Main declarations

* `MeasureTheory.Measure.map_eq_map_iff_map_eq_map_of_add_eq_add`
-/

@[expose] public section

open MeasureTheory Measure Set

namespace MeasureTheory.Measure

/-- If `μ₁ + μm = μ₂ + μp` with `μ₂`, `μm` finite, and `f` measurable, then `map f μ₁ = map f μ₂ ↔ map f μp = map f μm`. -/
theorem map_eq_map_iff_map_eq_map_of_add_eq_add {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β]
    (μ₁ μ₂ μp μm : Measure α) [IsFiniteMeasure μ₂] [IsFiniteMeasure μm]
    (h : μ₁ + μm = μ₂ + μp)
    {f : α → β} (hf : Measurable f) :
    Measure.map f μ₁ = Measure.map f μ₂ ↔ Measure.map f μp = Measure.map f μm := by
  have key : ∀ s : Set α, MeasurableSet s → μ₁ s + μm s = μ₂ s + μp s := by
    intro s hs
    have h' : (μ₁ + μm) s = (μ₂ + μp) s := by rw [h]
    simpa [add_apply] using h'
  constructor
  · intro heq
    ext s hs
    simp only [Measure.map_apply hf hs]
    have h1 : μ₁ (f ⁻¹' s) = μ₂ (f ⁻¹' s) := by
      have h3 : (Measure.map f μ₁) s = (Measure.map f μ₂) s := by rw [heq]
      simpa [Measure.map_apply hf hs] using h3
    have h2 := key (f ⁻¹' s) (hf hs)
    rw [h1] at h2
    exact ((WithTop.add_left_inj (measure_ne_top μ₂ _)).mp h2).symm
  · intro heq
    ext s hs
    simp only [Measure.map_apply hf hs]
    have h1 : μp (f ⁻¹' s) = μm (f ⁻¹' s) := by
      have h3 : (Measure.map f μp) s = (Measure.map f μm) s := by rw [heq]
      simpa [Measure.map_apply hf hs] using h3
    have h2 := key (f ⁻¹' s) (hf hs)
    rw [h1] at h2
    exact (WithTop.add_right_inj (measure_ne_top μm _)).mp h2

end MeasureTheory.Measure
