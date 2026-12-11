/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2`, asking for a path of at least `K` edges from `0` to `2`. -/
private abbrev path (K : ℕ) : LongestPathInstance := (3, [(0, 1), (1, 2)], K, 0, 2)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LongestPathInstance) :
    longestPathDec (bitEncode i) = true ↔ WellFormed i ∧ LongestPathFeasible i := by
  simp [longestPathDec, bitDecode_bitEncode]

/-- The whole path `0, 1, 2` has two edges. -/
private theorem path2_feasible : LongestPathFeasible (path 2) := by
  refine ⟨[0, 1, 2], by decide, le_rfl, rfl, rfl, fun j h => ?_⟩
  simp only [List.length_cons, List.length_nil] at h
  rcases j with _ | _ | j
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · omega

/-- The decision problem accepts the path with bound `2`. -/
example : longestPathDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [longestPathDec, bitDecode_bitEncode, hw, path2_feasible]

/-- A path through three vertices repeats none, so it has at most two edges. -/
private theorem path3_infeasible : ¬ LongestPathFeasible (path 3) := by
  rintro ⟨p, hnd, hK, -⟩
  have := hnd.length_le_card
  simp only [Fintype.card_fin] at this
  change 3 + 1 ≤ p.length at hK
  omega

/-- The decision problem rejects the well-formed path with bound `3`. -/
example : WellFormed (path 3) ∧ longestPathDec (bitEncode (path 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestPathDec, bitDecode_bitEncode, path3_infeasible]

/-- The bound is not constrained, and the one-vertex path from `0` to `0` has length `0`. -/
private theorem point_feasible :
    LongestPathFeasible ((1, [], 0, 0, 0) : LongestPathInstance) :=
  ⟨[0], by decide, le_rfl, rfl, rfl, fun j h => absurd h (by simp)⟩

/-- The decision problem accepts the one-vertex path with bound `0`. -/
example : longestPathDec (bitEncode ((1, [], 0, 0, 0) : LongestPathInstance)) = true := by
  have hw : WellFormed ((1, [], 0, 0, 0) : LongestPathInstance) := by unfold WellFormed; decide
  simp [longestPathDec, bitDecode_bitEncode, hw, point_feasible]

/-- The path with its first edge listed in both directions draws the same graph, so feasibility
alone holds. -/
private theorem doubled_feasible :
    LongestPathFeasible ((3, [(0, 1), (1, 0), (1, 2)], 2, 0, 2) : LongestPathInstance) := by
  refine ⟨[0, 1, 2], by decide, le_rfl, rfl, rfl, fun j h => ?_⟩
  simp only [List.length_cons, List.length_nil] at h
  rcases j with _ | _ | j
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · omega

/-- Well-formedness rejects the doubled edge, and so does the decision problem. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2)], 2, 0, 2) : LongestPathInstance) ∧
    longestPathDec
      (bitEncode ((3, [(0, 1), (1, 0), (1, 2)], 2, 0, 2) : LongestPathInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2)], 2, 0, 2) : LongestPathInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [longestPathDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an end vertex out of range, and a loop. -/
example : ¬ WellFormed ((3, [(0, 1)], 1, 0, 3) : LongestPathInstance) ∧
    ¬ WellFormed ((3, [(1, 1)], 1, 0, 2) : LongestPathInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestPathDec [true] = false := by
  have h : bitDecode (α := LongestPathInstance) [true] = none := rfl
  simp [longestPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestPath
