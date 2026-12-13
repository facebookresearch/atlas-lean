/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.FiniteWindowCriterion

open Set MeasureTheory
open scoped ENNReal

-- In a point-mass space split the whole space at its atom.
example : Measure.dirac false ({false} : Set Bool) + Measure.dirac false (univ \ {false}) =
    Measure.dirac false univ :=
  (nullMeasurableSet_iff_measure_add_sdiff MeasurableSet.univ (by simp) (subset_univ _)).mp
    (MeasurableSet.singleton false).nullMeasurableSet

-- Equal outer masses on a finite interval imply completion measurability, not just a bound.
example {A : Set ℝ} (hA : A ⊆ Icc 0 1)
    (h : volume A + volume (Icc 0 1 \ A) = volume (Icc (0 : ℝ) 1)) :
    NullMeasurableSet A volume :=
  (nullMeasurableSet_iff_measure_add_sdiff measurableSet_Icc (by simp [Real.volume_Icc]) hA).mpr h

private abbrev atom (n : ℕ) : Set ℕ := {n}

private lemma atom_cover : ⋃ n, atom n = univ := by ext x; simp [atom]

-- Exact splitting on every point of counting measure.
example (n : ℕ) : Measure.count (atom n ∩ {1}) + Measure.count (atom n \ {1}) =
    Measure.count (atom n) :=
  (nullMeasurableSet_iff_forall_measure_inter_add_sdiff (fun n ↦ MeasurableSet.singleton n)
    (fun _ ↦ by simp) atom_cover {1}).mp (MeasurableSet.singleton _).nullMeasurableSet n

example {A : Set ℕ} (h : ∀ n, Measure.count (atom n ∩ A) + Measure.count (atom n \ A) =
    Measure.count (atom n)) : NullMeasurableSet A Measure.count :=
  (nullMeasurableSet_iff_forall_measure_inter_add_sdiff (fun n ↦ MeasurableSet.singleton n)
    (fun _ ↦ by simp) atom_cover A).mpr h

-- Both directions of the real-line finite-interval test; one window is empty.
example : volume (∅ : Set ℝ) + volume (Ioo (1 : ℝ) 0 \ ∅) = ENNReal.ofReal (0 - 1 : ℝ) :=
  (Real.nullMeasurableSet_iff_volume_add_Ioo_sdiff (empty_subset _)).mp
    MeasurableSet.empty.nullMeasurableSet

example {A : Set ℝ} (hA : A ⊆ Ioo 0 1) (h : volume A + volume (Ioo 0 1 \ A) = 1) :
    NullMeasurableSet A volume :=
  (Real.nullMeasurableSet_iff_volume_add_Ioo_sdiff hA).mpr (by simpa using h)

-- The singleton splits a symmetric window of radius one without loss of length.
example : volume (Ioo (-1 : ℝ) 1 ∩ {0}) + volume (Ioo (-1 : ℝ) 1 \ {0}) = 2 := by
  simpa using (Real.nullMeasurableSet_iff_volume_split_Ioo_nat {0}).mp
    (MeasurableSet.singleton _).nullMeasurableSet 1 (by decide)

-- Recover a global conclusion from just the finite symmetric windows.
example (A : Set ℝ) (h : ∀ n : ℕ, 0 < n →
    volume (Ioo (-(n : ℝ)) n ∩ A) + volume (Ioo (-(n : ℝ)) n \ A) = 2 * n) :
    NullMeasurableSet A volume := (Real.nullMeasurableSet_iff_volume_split_Ioo_nat A).mpr h
