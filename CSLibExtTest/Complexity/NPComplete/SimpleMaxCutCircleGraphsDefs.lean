/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutCircleGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutCircleGraphsDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev tri (K : ℕ) : MaxCutInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The side `{0}` cuts the two edges at `0`. -/
private theorem tri_two : MaxCutFeasible (tri 2) :=
  ⟨{0}, by decide, [(0, 1), (0, 2)], by decide, by decide, by decide⟩

/-- No cut of the triangle has size `3`: an odd cycle cannot have every edge cross. -/
private theorem tri_not_three : ¬ MaxCutFeasible (tri 3) := by
  rintro ⟨S, -, cut, hsub, hlen, hcross⟩
  obtain rfl : cut = [(0, 1), (1, 2), (0, 2)] := hsub.eq_of_length_le (by simpa using hlen)
  have a := hcross (0, 1) (by simp)
  have b := hcross (1, 2) (by simp)
  have c := hcross (0, 2) (by simp)
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> simp_all

/-- Three pairwise interleaving chords model the triangle. -/
private theorem triEdges_isCircleGraph : PathwidthCircleGraphs.IsCircleGraph
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  refine ⟨[(0, 3), (1, 4), (2, 5)], by decide, by decide, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  intro a b
  simp only [Equiv.refl_apply, DominatingSetCircleGraph.circleGraph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- The chords `(0, 3)`, `(2, 5)`, `(4, 7)`, `(1, 6)` model the 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private theorem c4_isCircleGraph : PathwidthCircleGraphs.IsCircleGraph
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  refine ⟨[(0, 3), (2, 5), (4, 7), (1, 6)], by decide, by decide, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  intro a b
  simp only [Equiv.refl_apply, DominatingSetCircleGraph.circleGraph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- The triangle is a circle graph with a cut of size `2`: accepted with `K = 2`. -/
example : simpleMaxCutCircleGraphsDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) :=
    ⟨by unfold MaxCut.WellFormed; decide, triEdges_isCircleGraph, by decide⟩
  simp [simpleMaxCutCircleGraphsDec, bitDecode_bitEncode, hw, tri_two]

/-- The triangle is a well-formed circle graph instance with no cut of size `3`: rejected. -/
example : WellFormed (tri 3) ∧ simpleMaxCutCircleGraphsDec (bitEncode (tri 3)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide, triEdges_isCircleGraph, by decide⟩,
    by simp [simpleMaxCutCircleGraphsDec, bitDecode_bitEncode, tri_not_three]⟩

/-- The 4-cycle is a circle graph, and the side `{0, 2}` cuts all four edges: accepted with
`K = 4`. -/
example : simpleMaxCutCircleGraphsDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4) : MaxCutInstance)) = true := by
  have hw : WellFormed ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4) : MaxCutInstance) :=
    ⟨by unfold MaxCut.WellFormed; decide, c4_isCircleGraph, by decide⟩
  have hf : MaxCutFeasible ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4) : MaxCutInstance) :=
    ⟨{0, 2}, by decide, [(0, 1), (1, 2), (2, 3), (0, 3)], by decide, by decide, by decide⟩
  simp [simpleMaxCutCircleGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The empty side and the empty cut meet the bound `0`, but `K = 0` is malformed. -/
example : MaxCutFeasible ((1, [], 0) : MaxCutInstance) ∧
    simpleMaxCutCircleGraphsDec (bitEncode ((1, [], 0) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : MaxCutInstance) := fun h => absurd h.2.2 (by decide)
  exact ⟨⟨∅, by decide, [], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutCircleGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although the side `{0}` cuts both copies. -/
example : MaxCutFeasible ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) :=
  ⟨⟨{0}, by decide, [(0, 1), (1, 0)], by decide, by decide, by decide⟩,
    fun h => absurd h.1 (by unfold MaxCut.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutCircleGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutCircleGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs
