/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.SetAlgebra.IntervalUnions

open Set MeasureTheory Real

-- A finite union can have no cells; a countable union can consist of a single point.
example : IsFiniteIntervalUnion ∅ := ⟨∅, finite_empty, by simp, sUnion_empty⟩

private lemma singleton_countable (x : ℝ) : IsCountableIntervalUnion {x} :=
  ⟨{{x}}, countable_singleton _, by simpa using (ordConnected_singleton (a := x)),
    sUnion_singleton _⟩

-- Removing a single point need not leave an interval, but it does leave a finite interval union.
example : IsFiniteIntervalUnion ({0}ᶜ : Set ℝ) :=
  IsFiniteIntervalUnion.compl ⟨{{0}}, finite_singleton _, by simpa using
    (ordConnected_singleton (a := (0 : ℝ))), sUnion_singleton _⟩

-- The algebra also contains the whole line and is closed under binary set difference.
example : IsFiniteIntervalUnion (univ : Set ℝ) := isSetAlgebra_finiteIntervalUnions.univ_mem

example {S T : Set ℝ} (hs : IsFiniteIntervalUnion S) (ht : IsFiniteIntervalUnion T) :
    IsFiniteIntervalUnion (S \ T) := isSetAlgebra_finiteIntervalUnions.sdiff_mem hs ht

-- The embedded natural numbers form a countable union of singleton intervals.
example : IsCountableIntervalUnion (⋃ n : ℕ, {(n : ℝ)}) :=
  IsCountableIntervalUnion.iUnion fun n ↦ singleton_countable n

-- The complement theorem produces a specific failure of the algebra closure axiom.
example : ¬∀ S : Set ℝ, IsCountableIntervalUnion S → IsCountableIntervalUnion Sᶜ := by
  obtain ⟨S, hs, hsc⟩ := exists_countableIntervalUnion_not_compl
  exact fun h ↦ hsc (h S hs)

-- Nor can the measurable sets of any sigma-algebra be exactly those countable unions.
example (m : MeasurableSpace ℝ) :
    ¬(∀ S : Set ℝ, m.MeasurableSet' S ↔ IsCountableIntervalUnion S) := by
  intro h
  apply not_isSetAlgebra_countableIntervalUnions
  exact ⟨(h _).mp m.measurableSet_empty,
    fun S hs ↦ (h _).mp (m.measurableSet_compl S ((h _).mpr hs)),
    fun S T hs ht ↦ (h _).mp (MeasurableSet.union (m := m) ((h _).mpr hs) ((h _).mpr ht))⟩
