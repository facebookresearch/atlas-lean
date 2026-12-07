/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutUndirectedPathGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode]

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

open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)

/-- The one-vertex graph with no edges is a tree. -/
private theorem bot_isTree : (⊥ : SimpleGraph (Fin 1)).IsTree :=
  ⟨SimpleGraph.Connected.mk fun u v => Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u,
    SimpleGraph.isAcyclic_bot⟩

/-- The triangle is an undirected path graph: every vertex takes the one-vertex path of a
one-vertex tree, and any two such paths meet. -/
private theorem tri_isUndirectedPathGraph :
    IsUndirectedPathGraph (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  refine ⟨1, ⊥, bot_isTree, fun _ => {0}, fun _ => ⟨0, 0, .nil, .nil, by simp⟩,
    fun u v huv => iff_of_true ?_ (by simp)⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The triangle is an undirected path graph with a cut of size `2`: accepted with `K = 2`. -/
example : simpleMaxCutUndirectedPathGraphsDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) :=
    ⟨by unfold MaxCut.WellFormed; decide, tri_isUndirectedPathGraph, by decide⟩
  simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode, hw, tri_two]

/-- The triangle is a well-formed undirected path graph instance with no cut of size `3`:
rejected. -/
example : WellFormed (tri 3) ∧ simpleMaxCutUndirectedPathGraphsDec (bitEncode (tri 3)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide, tri_isUndirectedPathGraph, by decide⟩,
    by simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode, tri_not_three]⟩

/-- The empty side and the empty cut meet the bound `0`, but `K = 0` is malformed. -/
example : MaxCutFeasible ((1, [], 0) : MaxCutInstance) ∧
    simpleMaxCutUndirectedPathGraphsDec (bitEncode ((1, [], 0) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : MaxCutInstance) := fun h => absurd h.2.2 (by decide)
  exact ⟨⟨∅, by decide, [], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although the side `{0}` cuts both copies. -/
example : MaxCutFeasible ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) :=
  ⟨⟨{0}, by decide, [(0, 1), (1, 0)], by decide, by decide, by decide⟩,
    fun h => absurd h.1 (by unfold MaxCut.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutUndirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs
