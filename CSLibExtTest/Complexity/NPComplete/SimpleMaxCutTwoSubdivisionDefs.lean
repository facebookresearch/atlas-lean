/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutTwoSubdivisionDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev tri (K : ℕ) : MaxCutInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The side `{0}` cuts the two edges at `0`. -/
private theorem tri_two : MaxCutFeasible (tri 2) :=
  ⟨{0}, by decide, [(0, 1), (0, 2)], by decide, by decide, by decide⟩

/-- The 2-subdivision of one edge `{0, 1}` adds the vertices `2` and `3` on it. -/
example : twoSubdivisionEdges 2 [(0, 1)] = [(0, 2), (2, 3), (3, 1)] := rfl

/-- The path `0 - 2 - 3 - 1`, the 2-subdivision of one edge, with bound `K`. -/
private abbrev p4 (K : ℕ) : MaxCutInstance := (4, [(0, 2), (2, 3), (3, 1)], K)

/-- The path `0 - 2 - 3 - 1` is the 2-subdivision of the edge `{0, 1}`. -/
private theorem p4_isTwoSubdivision :
    IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph 4 [(0, 2), (2, 3), (3, 1)]) :=
  ⟨2, [(0, 1)], by decide, ⟨by exact SimpleGraph.Iso.refl⟩⟩

/-- The triangle is not a 2-subdivision: its three vertices would be `m + 2 |es|`, so either
there are no subdivided edges and no edges at all, or `m ≤ 1` and no edge fits. -/
private theorem tri_not_isTwoSubdivision :
    ¬ IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  rintro ⟨m, es, ⟨-, hes⟩, ⟨e⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at hcard
  cases es with
  | nil =>
    have h := e.map_adj_iff.2 (show (Cslib.Complexity.Karp.edgeGraph 3
        [(0, 1), (1, 2), (0, 2)]).Adj 0 1 by
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      decide)
    simp [twoSubdivisionEdges, Cslib.Complexity.Karp.edgeGraph] at h
  | cons x xs =>
    have := hes x (List.mem_cons_self ..)
    simp only [List.length_cons] at hcard
    omega

/-- The path is a 2-subdivision and the side `{0, 3}` cuts its three edges: accepted with
`K = 3`. -/
example : simpleMaxCutTwoSubdivisionDec (bitEncode (p4 3)) = true := by
  have hw : WellFormed (p4 3) := ⟨by unfold MaxCut.WellFormed; decide, p4_isTwoSubdivision,
      by decide⟩
  have hf : MaxCutFeasible (p4 3) :=
    ⟨{0, 3}, by decide, [(0, 2), (2, 3), (3, 1)], by decide, by decide, by decide⟩
  simp [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode, hw, hf]

/-- The path has only three edges, so no cut has size `4`: the well-formed instance is
rejected. -/
example : WellFormed (p4 4) ∧ simpleMaxCutTwoSubdivisionDec (bitEncode (p4 4)) = false := by
  have hf : ¬ MaxCutFeasible (p4 4) := by
    rintro ⟨S, -, cut, hsub, hlen, -⟩
    have h := hsub.length_le
    change cut.length ≤ 3 at h
    change 4 ≤ cut.length at hlen
    omega
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, p4_isTwoSubdivision, by decide⟩,
    by simp [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode, hf]⟩

/-- The triangle has a cut of size `2`, but it is not a 2-subdivision: rejected. -/
example : MaxCutFeasible (tri 2) ∧ simpleMaxCutTwoSubdivisionDec (bitEncode (tri 2)) = false := by
  have hw : ¬ WellFormed (tri 2) := fun h => tri_not_isTwoSubdivision h.2.1
  exact ⟨tri_two, by simp [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode, hw]⟩

/-- The empty side and the empty cut meet the bound `0`, but `K = 0` is malformed. -/
example : MaxCutFeasible ((1, [], 0) : MaxCutInstance) ∧
    simpleMaxCutTwoSubdivisionDec (bitEncode ((1, [], 0) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : MaxCutInstance) := fun h => absurd h.2.2 (by decide)
  exact ⟨⟨∅, by decide, [], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although the side `{0}` cuts both copies. -/
example : MaxCutFeasible ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) :=
  ⟨⟨{0}, by decide, [(0, 1), (1, 0)], by decide, by decide, by decide⟩,
    fun h => absurd h.1 (by unfold MaxCut.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutTwoSubdivisionDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutTwoSubdivisionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision
