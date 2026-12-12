/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.UnitBallDimension

open MeasureTheory Metric Filter
open scoped Topology

local notation "V" => (fun n : ℕ ↦ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))

-- The recurrence includes the degenerate starting dimension.
example : V 2 = Real.pi * V 0 := by
  simpa using Real.volume_unitBall_add_two 0

-- For all sufficiently large dimensions the unit ball has less than one percent of a unit of volume.
example : ∀ᶠ n : ℕ in atTop, V n < 1 / 100 :=
  Real.tendsto_volume_unitBall_atTop.eventually_lt_const (by norm_num)

-- The adjacent even dimension cannot tie the maximizer.
example : V 6 < V 5 := Real.volume_unitBall_lt_five (by decide)

-- Equality with the maximal volume characterizes its dimension in both directions.
example (n : ℕ) : V n = V 5 ↔ n = 5 := by
  refine ⟨fun h ↦ by_contra (fun hn ↦ (Real.volume_unitBall_lt_five hn).ne h), ?_⟩
  rintro rfl
  rfl
