/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BallMassCoveringPacking

open InformationTheory Metric MeasureTheory Set
open scoped ENNReal NNReal

-- A point mass and a singleton set attain both mass bounds at radius zero.
example := by
  let μ : Measure ℝ := Measure.dirac 0
  have h := ball_mass_covering_packing μ ({0}:Set ℝ) 0 1 1 (by simp) (by simp) 1 1
    (by intro x; exact (measure_mono (Set.subset_univ _)).trans_eq (by simp [μ]))
    (by intro x hx; obtain rfl := Set.mem_singleton_iff.mp hx; simp [μ])
  exact h.2
