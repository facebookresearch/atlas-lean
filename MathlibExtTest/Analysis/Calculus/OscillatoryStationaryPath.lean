/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.OscillatoryStationaryPath

open OscillatoryStationaryPath Set

-- The extension agrees with the prescribed value and has two-sided zero velocity there.
example : curve 0 = (0, 0) ∧ deriv curve 0 = 0 :=
  ⟨by simp [curve], contDiff_curve.2.deriv⟩

-- Restrict the global regularity to the actual interval of the exercise.
example : ContDiffOn ℝ 1 curve (Icc (0 : ℝ) 1) := contDiff_curve.1.contDiffOn

-- The endpoint t=1 cannot be a stationary time: coverage rules out any missing final root.
example : deriv curve 1 ≠ 0 := by
  obtain ⟨T, -, -, hiff, hT⟩ := stationary_times
  intro h
  obtain ⟨k, hk⟩ := (hiff 1 zero_lt_one).mp h
  exact (hT k).1.2.ne hk

-- The first two indexed times are both stationary, with opposite signs on the horizontal axis.
example : ∃ u v : ℝ, 0 < v ∧ v < u ∧ u < 1 ∧ deriv curve u = 0 ∧ deriv curve v = 0 ∧
    (curve u).2 = 0 ∧ (curve v).2 = 0 ∧ (curve u).1 < 0 ∧ 0 < (curve v).1 := by
  obtain ⟨T, hanti, -, hiff, hT⟩ := stationary_times
  obtain ⟨hu, -, hyu, hxu⟩ := hT 0
  obtain ⟨hv, -, hyv, hxv⟩ := hT 1
  refine ⟨T 0, T 1, hv.1, hanti (by decide : 0 < 1), hu.2, (hiff _ hu.1).mpr ⟨0, rfl⟩,
    (hiff _ hv.1).mpr ⟨1, rfl⟩, hyu, hyv, ?_, ?_⟩
  · simpa using hxu
  · simpa using hxv
