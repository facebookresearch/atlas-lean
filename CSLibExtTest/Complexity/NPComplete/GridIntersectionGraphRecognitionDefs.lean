/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GridIntersectionGraphRecognitionInstance) :
    gridIntersectionGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i := by
  simp [gridIntersectionGraphRecognitionDec, bitDecode_bitEncode]

/-- The complete bipartite graph `K₂,₂`: two vertices on each side, all four edges. -/
private abbrev k22 : GridIntersectionGraphRecognitionInstance :=
  (2, 2, [(0, 0), (0, 1), (1, 0), (1, 1)])

/-- Two vertices on each side and the single edge `(0, 0)`. -/
private abbrev oneEdge : GridIntersectionGraphRecognitionInstance := (2, 2, [(0, 0)])

/-- `K₂,₂` is well formed. -/
example : WellFormed k22 := by unfold WellFormed; decide

/-- `K₂,₂` is a grid intersection graph: two horizontal segments at heights `0` and `1` from
`x = 0` to `x = 1`, crossed by two vertical segments at `x = 0` and `x = 1`. -/
private theorem k22_feasible : GridIntersectionGraphRecognitionFeasible k22 :=
  ⟨fun u => ((u : ℕ), 0, 1), fun w => ((w : ℕ), 0, 1), by decide⟩

/-- A single edge among two vertices per side is a grid intersection graph: the second segments
of each side lie away from everything. -/
example : GridIntersectionGraphRecognitionFeasible oneEdge :=
  ⟨fun u => (0, 3 * (u : ℕ), 3 * (u : ℕ)), fun w => (3 * (w : ℕ), 10 * (w : ℕ), 10 * (w : ℕ)),
    by decide⟩

/-- Segments that touch at an end point meet: a horizontal segment from `(0, 0)` to `(1, 0)` and
a vertical one from `(1, 0)` to `(1, 1)` give an edge. -/
example : GridIntersectionGraphRecognitionFeasible (1, 1, [(0, 0)]) :=
  ⟨fun _ => (0, 0, 1), fun _ => (1, 0, 1), by decide⟩

/-- The decision problem accepts the encoding of `K₂,₂`. -/
example : gridIntersectionGraphRecognitionDec (bitEncode k22) = true := by
  have hw : WellFormed k22 := by unfold WellFormed; decide
  simp [gridIntersectionGraphRecognitionDec, bitDecode_bitEncode, hw, k22_feasible]

/-- It rejects a malformed feasible instance: an edge `(0, 1)` with only one vertex on the second
side is never tested by feasibility, which a lone pair of far-apart segments satisfies, and only
well formedness rejects it. -/
example : GridIntersectionGraphRecognitionFeasible (1, 1, [(0, 1)]) ∧
    gridIntersectionGraphRecognitionDec
      (bitEncode ((1, 1, [(0, 1)]) : GridIntersectionGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, 1, [(0, 1)]) : GridIntersectionGraphRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => (0, 0, 0), fun _ => (5, 5, 5), by decide⟩,
    by simp [gridIntersectionGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed twice. -/
example : ¬ WellFormed ((1, 1, [(0, 0), (0, 0)]) : GridIntersectionGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- Malformed: a first-side endpoint `1` with only one vertex on that side. -/
example : ¬ WellFormed ((1, 2, [(1, 0)]) : GridIntersectionGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : gridIntersectionGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := GridIntersectionGraphRecognitionInstance) [true] = none := rfl
  simp [gridIntersectionGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition
