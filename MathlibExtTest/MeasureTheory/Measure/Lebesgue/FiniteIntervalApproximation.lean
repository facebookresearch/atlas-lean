/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.FiniteIntervalApproximation

open MeasureTheory Set
open scoped ENNReal

-- No intervals are needed for the empty set.
example : Real.IsFiniteDisjointOpenIntervalUnion ∅ :=
  ⟨∅, by simp, by simp, by simp⟩

-- A nonempty family can consist of just one bounded interval.
example : Real.IsFiniteDisjointOpenIntervalUnion (Ioo 0 1) := by
  refine ⟨{Ioo 0 1}, ?_, by simp, by simp⟩
  rintro I hI
  exact ⟨0, 1, zero_lt_one, Finset.mem_singleton.mp hI⟩

-- Separate a single compact point inside a bounded neighborhood.
example : ∃ G, Real.IsFiniteDisjointOpenIntervalUnion G ∧ {0} ⊆ G ∧ G ⊆ Ioo (-1) 1 :=
  Real.exists_finiteDisjointOpenIntervalUnion_between (isCompact_singleton (x := (0 : ℝ)))
    isOpen_Ioo (singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩)

-- Apply the forward implication at an explicit error to a closed unit interval.
example : ∃ G, Real.IsFiniteDisjointOpenIntervalUnion G ∧
    volume (Icc 0 1 \ G) + volume (G \ Icc 0 1) < 1 / 10 :=
  (Real.nullMeasurableSet_iff_finiteDisjointOpenIntervalUnion (A := Icc 0 1)
    (by simp [Real.volume_Icc])).mp measurableSet_Icc.nullMeasurableSet _ (by norm_num)

-- The converse works for a bounded subset even when no original measurability is known.
example {A : Set ℝ} (hA : A ⊆ Icc 0 1) (h : ∀ ε : ℝ≥0∞, ε ≠ 0 →
    ∃ G, Real.IsFiniteDisjointOpenIntervalUnion G ∧ volume (A \ G) + volume (G \ A) < ε) :
    NullMeasurableSet A volume :=
  (Real.nullMeasurableSet_iff_finiteDisjointOpenIntervalUnion
    (ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hA))).mpr h
