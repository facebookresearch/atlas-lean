/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.Convex.SquareGridStrip

open MathlibExt.Geometry SquareGridCell Set

private def lowerLeft : SquareGridCell 2 := (0, 0)
private def lowerRight : SquareGridCell 2 := (1, 0)

/-- The closed cells on either side of the shared side contain its endpoint. -/
example : ((1, 0) : ℝ × ℝ) ∈ lowerLeft.closedBox ∩ lowerRight.closedBox := by
  norm_num [closedBox, lowerLeft, lowerRight]

/-- The right-hand cell is excluded when the strip meets it only on the shared side. -/
example : lowerRight ∉ lowerLeft.cellsMeetingStrip lowerLeft := by
  rw [mem_cellsMeetingStrip, strip_self]
  rintro ⟨p, hp⟩
  have hle : p.1 ≤ (1 : ℝ) := by
    simpa [closedBox, lowerLeft] using hp.1.1.2
  have hlt : (1 : ℝ) < p.1 := by
    simpa [openBox, lowerRight] using hp.2.1.1
  exact (not_lt_of_ge hle) hlt

private def start : SquareGridCell 3 := (0, 0)
private def middle : SquareGridCell 3 := (1, 0)
private def finish : SquareGridCell 3 := (2, 0)

/-- The strip may meet a cell different from either of its endpoints. -/
example : middle ∈ start.cellsMeetingStrip finish := by
  rw [mem_cellsMeetingStrip]
  refine ⟨(3 / 2, 1 / 2), ?_, ?_⟩
  · have hx : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ start.closedBox ∪ finish.closedBox :=
      Or.inl (by norm_num [closedBox, start])
    have hy : ((5 / 2, 1 / 2) : ℝ × ℝ) ∈ start.closedBox ∪ finish.closedBox :=
      Or.inr (by norm_num [closedBox, finish])
    refine segment_subset_convexHull (𝕜 := ℝ) hx hy ?_
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [smul_eq_mul]
  · norm_num [openBox, middle]
