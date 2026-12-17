/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.NowhereEquivalence
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Tests for nowhere equivalence of σ-algebras

* When every measurable set of positive measure has a measurable subset of strictly smaller
  positive measure, the σ-algebra is nowhere equivalent to the trivial σ-algebra, for a measure of
  any total mass (`isNowhereEquivalent_bot`). For a complete atomless probability measure this is
  the wanted definition, which is the general predicate.
* A σ-algebra is nowhere equivalent to itself exactly under the zero measure
  (`isNowhereEquivalent_self_iff`), which is not a probability measure.
-/

open MeasureTheory MathlibExt.MeasureTheory
open scoped symmDiff

namespace MathlibExtTest.MeasureTheory.NowhereEquivalence

variable {Ω : Type*} {F : MeasurableSpace Ω}

/-- If every measurable set of positive measure has a measurable subset of strictly smaller
positive measure, the σ-algebra is nowhere equivalent to the trivial σ-algebra, whatever the total
mass of the measure. -/
theorem isNowhereEquivalent_bot (μ : Measure[F] Ω)
    (hatomless : ∀ A : Set Ω, MeasurableSet[F] A → 0 < μ A →
      ∃ B : Set Ω, B ⊆ A ∧ MeasurableSet[F] B ∧ 0 < μ B ∧ μ B < μ A) :
    IsNowhereEquivalent μ ⊥ := by
  intro D hD hpos
  obtain ⟨B, hBD, hB, hBpos, hBlt⟩ := hatomless D hD hpos
  refine ⟨B, hB, hBD, ?_⟩
  rintro D1 ⟨D', hD', rfl⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp hD' with rfl | rfl
  · rw [Set.inter_empty, ← Set.bot_eq_empty, symmDiff_bot]
    exact hBpos
  · rw [Set.inter_univ, symmDiff_of_le hBD,
      measure_sdiff hBD hB.nullMeasurableSet (ne_top_of_lt hBlt)]
    exact tsub_pos_of_lt hBlt

/-- A σ-algebra is nowhere equivalent to itself exactly under the zero measure: a set of positive
measure contains no measurable set that its own trace fails to match. -/
theorem isNowhereEquivalent_self_iff (μ : Measure[F] Ω) : IsNowhereEquivalent μ F ↔ μ = 0 := by
  constructor
  · intro h
    by_contra hμ
    obtain ⟨D0, hD0, -, hne⟩ := h Set.univ MeasurableSet.univ (Measure.measure_univ_pos.mpr hμ)
    have := hne D0 ⟨D0, hD0, (Set.univ_inter D0).symm⟩
    simp at this
  · rintro rfl D - hpos
    simp at hpos

/-- The wanted definition is the general predicate. -/
example (μ : Measure[F] Ω) [IsProbabilityMeasure μ] [μ.IsComplete] (m : MeasurableSpace Ω)
    (hle : m ≤ F)
    (hatomless : ∀ A : Set Ω, MeasurableSet[F] A → 0 < μ A →
      ∃ B : Set Ω, B ⊆ A ∧ MeasurableSet[F] B ∧ 0 < μ B ∧ μ B < μ A) :
    (WantedExt.Economics.NowhereEquivalenceWanted.IsNowhereEquivalent Ω μ m hle hatomless).1 =
      IsNowhereEquivalent μ m :=
  rfl

/-- On a complete atomless probability space, the σ-algebra is nowhere equivalent to the trivial
σ-algebra, through the wanted definition's law. -/
example (μ : Measure[F] Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
    (hatomless : ∀ A : Set Ω, MeasurableSet[F] A → 0 < μ A →
      ∃ B : Set Ω, B ⊆ A ∧ MeasurableSet[F] B ∧ 0 < μ B ∧ μ B < μ A) :
    (WantedExt.Economics.NowhereEquivalenceWanted.IsNowhereEquivalent Ω μ ⊥ bot_le
      hatomless).1 :=
  (WantedExt.Economics.NowhereEquivalenceWanted.IsNowhereEquivalent Ω μ ⊥ bot_le
    hatomless).2.2 (isNowhereEquivalent_bot μ hatomless)

end MathlibExtTest.MeasureTheory.NowhereEquivalence
