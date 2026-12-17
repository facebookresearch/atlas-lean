/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumSubgraphMatchingDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumSubgraphMatchingInstance) :
    maximumSubgraphMatchingDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumSubgraphMatchingFeasible i := by
  simp [maximumSubgraphMatchingDec, bitDecode_bitEncode]

/-- Arcs are directed: the arc `(0, 1)` gives no arc `(1, 0)`. -/
example : (digraphOfArcs 2 [(0, 1)]).Adj 0 1 ∧ ¬ (digraphOfArcs 2 [(0, 1)]).Adj 1 0 := by
  simp [digraphOfArcs]

/-- Two copies of the arc `0 → 1`, asking for two matched pairs. -/
private abbrev yes : MaximumSubgraphMatchingInstance := (2, [(0, 1)], 2, [(0, 1)], 2)

/-- The two-arc instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- Matching each vertex to itself preserves the arc and the non-arcs. -/
private theorem yes_feasible : MaximumSubgraphMatchingFeasible yes := by
  refine ⟨{(0, 0), (1, 1)}, by decide, ?_⟩
  unfold GraphG GraphH digraphOfArcs
  decide

/-- The two-arc instance is accepted. -/
example : maximumSubgraphMatchingDec (bitEncode yes) = true := by
  simp [maximumSubgraphMatchingDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The arc `0 → 1` against one vertex with no arc, asking for two matched pairs. -/
private abbrev no : MaximumSubgraphMatchingInstance := (2, [(0, 1)], 1, [], 2)

/-- The arc against an arcless vertex is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- Two pairs must use both vertices of `G`, whose arc has no image in `H`. -/
private theorem no_not_feasible : ¬ MaximumSubgraphMatchingFeasible no := by
  rintro ⟨R, hR, hiff⟩
  have hu : R = Finset.univ :=
    Finset.eq_univ_of_card R (le_antisymm (Finset.card_le_univ R) (by simpa using hR))
  have h := hiff (⟨0, by decide⟩, ⟨0, by decide⟩) (by simp [hu])
    (⟨1, by decide⟩, ⟨0, by decide⟩) (by simp [hu])
  simp [GraphG, GraphH, digraphOfArcs] at h

/-- The instance is rejected although it is well formed. -/
example : maximumSubgraphMatchingDec (bitEncode no) = false := by
  simp [maximumSubgraphMatchingDec, bitDecode_bitEncode, no_not_feasible]

/-- Two one-vertex graphs with a loop, asking for one matched pair. -/
private abbrev loops : MaximumSubgraphMatchingInstance := (1, [(0, 0)], 1, [(0, 0)], 1)

/-- Matching the two looped vertices satisfies the feasibility predicate. -/
private theorem loops_feasible : MaximumSubgraphMatchingFeasible loops := by
  refine ⟨{(0, 0)}, by decide, ?_⟩
  unfold GraphG GraphH digraphOfArcs
  decide

/-- A loop makes the instance malformed. -/
private theorem loops_not_wellFormed : ¬ WellFormed loops := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance with loops is rejected. -/
example : maximumSubgraphMatchingDec (bitEncode loops) = false := by
  simp [maximumSubgraphMatchingDec, bitDecode_bitEncode, loops_not_wellFormed]

/-- Malformed: a repeated arc. -/
example : ¬ WellFormed (2, [(0, 1), (0, 1)], 2, [], 1) := by unfold WellFormed; decide

/-- Malformed: an arc endpoint out of range in `H`. -/
example : ¬ WellFormed (2, [], 2, [(0, 2)], 1) := by unfold WellFormed; decide

/-- Malformed: the bound is zero. -/
example : ¬ WellFormed (2, [], 2, [], 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumSubgraphMatchingDec [true] = false := by
  have h : bitDecode (α := MaximumSubgraphMatchingInstance) [true] = none := rfl
  simp [maximumSubgraphMatchingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching
