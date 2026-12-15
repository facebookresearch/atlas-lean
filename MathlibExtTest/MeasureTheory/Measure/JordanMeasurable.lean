/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.JordanMeasurable

open Set Bornology MeasureTheory

private abbrev Line := Fin 1 → ℝ
private def point (x : Line) : Set Line := {x}

private lemma point_jordan (x : Line) : IsJordanMeasurable (point x) :=
  ⟨isCompact_singleton.isBounded,
    measure_mono_null isClosed_singleton.frontier_subset (measure_singleton _)⟩

-- The definition includes the empty family of points in dimension zero.
example : IsJordanMeasurable (∅ : Set (Fin 0 → ℝ)) := by
  simp [IsJordanMeasurable]

-- Closure and interior may differ even for the same Jordan measurable set.
example : IsJordanMeasurable (closure (point 0)) := (point_jordan 0).closure
example : IsJordanMeasurable (interior (point 0)) := (point_jordan 0).interior

-- Overlapping pairs, disjoint points, and removal of an endpoint.
example : IsJordanMeasurable ((point 0 ∪ point 1) ∪ (point 1 ∪ point 2)) :=
  ((point_jordan 0).union (point_jordan 1)).union ((point_jordan 1).union (point_jordan 2))
example : IsJordanMeasurable (point 0 ∩ point 1) := (point_jordan 0).inter (point_jordan 1)
example : IsJordanMeasurable ((point 0 ∪ point 1) \ point 1) :=
  ((point_jordan 0).union (point_jordan 1)).sdiff (point_jordan 1)

-- Use the closure-null criterion in both directions on a bounded closed null set.
example : volume (closure (point 1)) = 0 :=
  (isJordanMeasurable_iff_volume_closure_eq_zero (s := point 1) isCompact_singleton.isBounded
    (measure_singleton _)).mp (point_jordan 1)
example : IsJordanMeasurable (point 1) :=
  (isJordanMeasurable_iff_volume_closure_eq_zero (s := point 1) isCompact_singleton.isBounded
    (measure_singleton _)).mpr (by simp [point])
