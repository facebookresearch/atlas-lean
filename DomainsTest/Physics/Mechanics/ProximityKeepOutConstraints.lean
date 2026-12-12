/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.Mechanics.ProximityKeepOutConstraints

/-! # Tests for the keep-out zone, docking corridor and attitude keep-out cone constraints -/

open Domains.Physics.Mechanics.ProximityKeepOutConstraints Matrix

-- The docking port itself lies in every corridor.
example (e r : Fin 3 → ℝ) (γ : ℝ) : r ∈ losCorridor e r γ := by
  simp [losCorridor, euclidNorm]

-- The center of a keep-out ball violates the keep-out constraint.
example (r₀ : Fin 3 → ℝ) : r₀ ∉ kozFeasible 1 r₀ := by
  simp [kozFeasible, kozFunction]

-- The keep-out constraint for the unit ball is not convex.
example (r₀ : Fin 3 → ℝ) : ¬ Convex ℝ (kozFeasible 1 r₀) :=
  not_convex_kozFeasible Matrix.PosDef.one r₀

-- A sensor axis pointing away from the sun: the attitude keep-out set is not convex.
example (θ : ℝ) : ¬ Convex ℝ (attitudeKeepOut ![1, 0, 0] ![1, 0, 0] θ) :=
  not_convex_attitudeKeepOut (by simp [dotProduct, Fin.sum_univ_three])
    (by simp [dotProduct, Fin.sum_univ_three]) θ
