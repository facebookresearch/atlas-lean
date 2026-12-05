/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutStronglyChordalDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutStronglyChordalDec, bitDecode_bitEncode]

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

open StronglyChordalSplitHamiltonianPath (IsStronglyChordal)

/-- A graph on three vertices is strongly chordal: an induced cycle of length at least `4`
needs four vertices, and a cycle of length at least `6` would repeat a vertex. -/
private theorem triEdges_isStronglyChordal :
    IsStronglyChordal (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  refine ⟨fun k hk ⟨f⟩ => ?_, fun v c hc _ h6 => ?_⟩
  · have := Fintype.card_le_of_injective f f.injective
    simp at this
    omega
  · have h := hc.support_nodup.length_le_card
    rw [List.length_tail, SimpleGraph.Walk.length_support] at h
    simp at h
    omega

/-- The 4-cycle is an induced 4-cycle of itself, so it is not chordal. -/
private theorem c4_indCycle : (SimpleGraph.cycleGraph 4).IsIndContained
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  refine ⟨{ toEmbedding := Function.Embedding.refl _, map_rel_iff' := fun {a b} => ?_ }⟩
  simp only [Function.Embedding.refl_apply, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj, SimpleGraph.cycleGraph_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- The triangle is strongly chordal with a cut of size `2`: accepted with `K = 2`. -/
example : simpleMaxCutStronglyChordalDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) :=
    ⟨by unfold MaxCut.WellFormed; decide, triEdges_isStronglyChordal, by decide⟩
  simp [simpleMaxCutStronglyChordalDec, bitDecode_bitEncode, hw, tri_two]

/-- The triangle is a well-formed strongly chordal instance with no cut of size `3`:
rejected. -/
example : WellFormed (tri 3) ∧ simpleMaxCutStronglyChordalDec (bitEncode (tri 3)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide, triEdges_isStronglyChordal, by decide⟩,
    by simp [simpleMaxCutStronglyChordalDec, bitDecode_bitEncode, tri_not_three]⟩

/-- The side `{0, 2}` cuts all four edges of the 4-cycle, but the 4-cycle is not chordal:
rejected with `K = 4`. -/
example : MaxCutFeasible ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4) : MaxCutInstance) ∧
    simpleMaxCutStronglyChordalDec
      (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 4) : MaxCutInstance) :=
    fun h => h.2.1.1 4 le_rfl c4_indCycle
  exact ⟨⟨{0, 2}, by decide, [(0, 1), (1, 2), (2, 3), (0, 3)], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutStronglyChordalDec, bitDecode_bitEncode, hw]⟩

/-- The empty side and the empty cut meet the bound `0`, but `K = 0` is malformed. -/
example : MaxCutFeasible ((1, [], 0) : MaxCutInstance) ∧
    simpleMaxCutStronglyChordalDec (bitEncode ((1, [], 0) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : MaxCutInstance) := fun h => absurd h.2.2 (by decide)
  exact ⟨⟨∅, by decide, [], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutStronglyChordalDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although the side `{0}` cuts both copies. -/
example : MaxCutFeasible ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) :=
  ⟨⟨{0}, by decide, [(0, 1), (1, 0)], by decide, by decide, by decide⟩,
    fun h => absurd h.1 (by unfold MaxCut.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutStronglyChordalDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutStronglyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal
