/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.NontrivialIntervalUnions

open MeasureTheory Set

private lemma nontrivial_half_open (a : ℝ) : (Ico a (a + 1)).Nontrivial := by
  apply nontrivial_of_exists_lt
  exact ⟨a, ⟨le_rfl, by linarith⟩, a + 1 / 2, ⟨by linarith, by linarith⟩, by linarith⟩

-- This uncountable half-open cover retains the endpoints it needs to cover the entire line.
example : ∃ C : Set ℝ, C.Countable ∧ ⋃ a ∈ C, Ico a (a + 1) = univ := by
  obtain ⟨C, hc, he⟩ := Real.exists_countable_subfamily_iUnion_intervals (fun a ↦ Ico a (a + 1))
    (fun _ ↦ ordConnected_Ico) nontrivial_half_open
  refine ⟨C, hc, he.trans (eq_univ_of_forall fun x ↦ ?_)⟩
  exact mem_iUnion.mpr ⟨x, le_rfl, by linarith⟩

-- No measurability of the set indexing these half-open intervals is needed.
example (T : Set ℝ) : MeasurableSet (⋃ a : T, Ico a.val (a.val + 1)) :=
  Real.measurableSet_iUnion_nontrivial_intervals _ (fun _ ↦ ordConnected_Ico)
    (fun a ↦ nontrivial_half_open a.val)

-- Allowing singleton intervals would invalidate the unconditional Borel conclusion.
example : ¬∀ S : Set ℝ, MeasurableSet (⋃ x ∈ S, Icc x x) := by
  obtain ⟨S, hS⟩ := Real.exists_not_measurableSet_biUnion_singleton_intervals
  exact fun h ↦ hS (h S)

-- In particular a family witnessing the failure cannot be countable.
example : ∃ S : Set ℝ, ¬S.Countable ∧ ¬MeasurableSet (⋃ x ∈ S, Icc x x) := by
  obtain ⟨S, hS⟩ := Real.exists_not_measurableSet_biUnion_singleton_intervals
  exact ⟨S, fun hc ↦ hS (MeasurableSet.biUnion hc (fun _ _ ↦ measurableSet_Icc)), hS⟩
