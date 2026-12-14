/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.SectionSupremumProjection

open Set MeasureTheory

-- A countable vertical coordinate suffices for the reverse implication: sections are measurable.
example (s : Set (ℝ × ℕ)) (hs : MeasurableSet s) : MeasurableSet (Prod.fst '' s) := by
  apply (measurable_projections_iff_measurable_section_suprema (X := ℝ) (Y := ℕ)).mpr _ s hs
  intro F hm _
  exact Measurable.iSup fun y ↦ hm.comp (measurable_prodMk_right (y := y))

-- With two vertical points the projection is a union of two slices; apply the forward direction.
example (F : ℝ × Bool → ℝ) (hm : Measurable F) (hF : ∀ z, F z ≤ -1) :
    Measurable fun x ↦ ⨆ y, F (x, y) := by
  have hp (s : Set (ℝ × Bool)) (hs : MeasurableSet s) : MeasurableSet (Prod.fst '' s) := by
    have he : Prod.fst '' s = (fun x ↦ (x, false)) ⁻¹' s ∪ (fun x ↦ (x, true)) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨⟨_, y⟩, hy, rfl⟩; cases y <;> simp_all
      · rintro (h | h)
        · exact ⟨(x, false), h, rfl⟩
        · exact ⟨(x, true), h, rfl⟩
    rw [he]; exact (measurable_prodMk_right hs).union (measurable_prodMk_right hs)
  apply (measurable_projections_iff_measurable_section_suprema.mp hp) F hm
  exact fun x ↦ ⟨-1, forall_mem_range.mpr fun y ↦ hF (x, y)⟩

-- The diagonal representation distinguishes both membership and nonmembership, even on two points.
example : ∃ F : Bool × Bool → ℝ, (∀ z, F z = 0 ∨ F z = 1) ∧
    (⨆ y, F (true, y)) = 1 ∧ (⨆ y, F (false, y)) = 0 := by
  obtain ⟨F, _, hv, he⟩ := exists_diagonal_indicator_section_supremum ({true} : Set Bool)
  exact ⟨F, hv, by simpa using he true, by simpa using he false⟩

-- Requiring the section supremum to be measurable fails even with a uniform upper bound of one.
example : ¬∀ F : ℝ × ℝ → ℝ, @Measurable _ _ ((borel ℝ).prod ⊤) _ F →
    (∀ z, 0 ≤ F z ∧ F z ≤ 1) → Measurable (fun x ↦ ⨆ y, F (x, y)) := by
  obtain ⟨F, hm, hv, hn⟩ := exists_bounded_measurable_nonmeasurable_section_supremum
  exact fun hall ↦ hn (hall F hm fun z ↦ by rcases hv z with h | h <;> simp [h])
