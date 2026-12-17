/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FeynmanPositiveFrequencyDelta

open Filter MeasureTheory Set WantedExt.Physics
open scoped Topology

example : feynmanDeltaPlus (0 : SchwartzMap ℝ ℂ) = 0 := map_zero _

-- On even tests the symmetric truncations vanish, leaving exactly the unit Dirac mass.
example (φ : SchwartzMap ℝ ℂ) (heven : Function.Even (fun x => φ x)) :
    feynmanDeltaPlus φ = φ 0 := by
  obtain ⟨_, hpv, hdelta, _⟩ := feynman_positive_frequency_delta φ
  have hzero (ε : ℝ) : (∫ x : ℝ in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)) = 0 := by
    let f := {x : ℝ | ε ≤ |x|}.indicator fun x : ℝ => φ x / (x : ℂ)
    have hneg (x : ℝ) : f (-x) = -f x := by
      by_cases hx : ε ≤ |x| <;> simp [f, hx, heven x, div_neg]
    rw [← integral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
    change (∫ x, f x) = 0
    have h := integral_neg_eq_self f (μ := volume)
    simp_rw [hneg, integral_neg] at h
    linear_combination -h / 2
  simp_rw [hzero] at hpv
  rw [hdelta, ← tendsto_nhds_unique tendsto_const_nhds hpv, mul_zero, add_zero,
    TemperedDistribution.delta_apply]
