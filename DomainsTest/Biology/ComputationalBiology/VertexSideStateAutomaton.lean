/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.VertexSideStateAutomaton

/-!
# Tests for endpoint classification

All examples use `0,1,2,3` for A,C,G,T. They compare actual reads, observed edges,
vertex states and one-vertex extensions. In the read AT at order one, the only real
edge joins the back of A to itself: it can extend a walk, but cannot extend a path
whose only vertex is A.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.VertexSideStateAutomaton

open Cslib.Bioinformatics.Assembly.FlankingVertexAutomaton
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (dnaComplement edges vertices)
open Domains.Biology.ComputationalBiology.VertexSideStateAutomaton

local notation "Word" => List (Fin 4)
local notation "Port" => Word × Side

-- The four-base side bound can be attained. Repeating the read AC adds no fifth real edge.
example :
    (sideEdges dnaComplement 1 [[0, 0], [0, 1], [0, 2], [0, 3], [0, 1]] [0] .back).card = 4 := by
  simp only [sideEdges, edges, Finset.sort_toFinset]
  decide

-- The two input pairs differ only at the back. Permuting and duplicating them, or starting
-- with the sentinel first, does not change the front base or undo a multi configuration.
example : let x : Option (Fin 4) × Option (Fin 4) := (some 1, some 0)
          let y : Option (Fin 4) × Option (Fin 4) := (some 1, none)
          vertexDFA.eval [x, x, y] = .visited (.single 1) .multi ∧
          vertexDFA.eval [y, x] = .visited (.single 1) .multi := by decide

example : sideSemilattice.sup (.single (0 : Fin 4)) (.single 2) = .multi ∧
    sideSemilattice.sup (.single (0 : Fin 4)) (.single 0) = .single 0 := by decide

-- AACGA and GACGA share ACG with two different incoming bases. The back of AAC has only
-- one real extension, but its neighbor's front branches. The back of ACG is unblocked.
example : let t := stateTable dnaComplement 3 [[0, 0, 1, 2, 0], [2, 0, 1, 2, 0]]
          (t [0, 0, 1]).side .back = some (.single 2) ∧
          tableFlanks t ([0, 0, 1], .back) = true ∧
          tableFlanks t ([0, 1, 2], .front) = true ∧
          tableFlanks t ([0, 1, 2], .back) = false := by decide

-- In AACGA alone the middle canonical vertex ACG can be crossed in both directions.
example : ∃ l r, IsNonbranchingWalk 3 [[0, 0, 1, 2, 0]] [l, ([0, 1, 2], .front), r] := by
  apply (internal_iff_walkThrough (n := 1) ?_).mp
  · decide
  · simp only [vertices, Finset.mem_sort]
    decide

private def ac : List Port := [([0], .front), ([1], .front)]

private theorem acWalk : IsNonbranchingWalk 1 [[0, 1]] ac := by
  refine ⟨by decide, ?_, List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton _⟩⟩
  · intro t ht
    simp only [ac, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [vertices, Finset.mem_sort] <;> decide
  · refine ⟨?_, ?_, extEdge dnaComplement [0] .back 1, ?_, ?_⟩ <;>
      simp only [degree, sideEdges, edges, Finset.sort_toFinset, Finset.mem_sort] <;> decide

-- The real edge AC traverses two degree-one sides; the two outer sides each carry only ε.
example : MaximalFor (IsNonbranchingWalk 1 [[0, 1]]) ac := by
  apply (maximalWalk_iff_table (n := 0) acWalk).mpr
  decide

-- A read of exactly k bases has no real edge: both ends of its singleton walk are blocked.
example : MaximalFor (IsNonbranchingWalk 1 [[0]]) [([0], .back)] := by
  have h : IsNonbranchingWalk 1 [[0]] [([0], .back)] := by
    refine ⟨by decide, ?_, List.isChain_singleton _⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    simp only [vertices, Finset.mem_sort]
    decide
  apply (maximalWalk_iff_table (n := 0) h).mpr
  change tableFlanks (stateTable dnaComplement 1 [[0]]) ([0], .back) = true ∧
    tableFlanks (stateTable dnaComplement 1 [[0]]) ([0], .front) = true
  decide

-- The shortest inverted loop: AT has one canonical vertex, so [A] is already a maximal
-- simple path. Its back is not flanking, and that very same oriented list is not a maximal walk.
example : let p : List Port := [([0], .front)]
          MaximalFor (IsNonbranchingPath 1 [[0, 3]]) p ∧
          ¬ MaximalFor (IsNonbranchingWalk 1 [[0, 3]]) p ∧
          tableFlanks (stateTable dnaComplement 1 [[0, 3]]) ([0], .back) = false := by
  dsimp only
  have onlyVertex {w : Word} (hw : w ∈ vertices dnaComplement 1 [[0, 3]]) : w = [0] := by
    have hset : (vertices dnaComplement 1 [[0, 3]]).toFinset = {[0]} := by
      simp only [vertices, Finset.sort_toFinset]
      decide
    have hmem := List.mem_toFinset.mpr hw
    rwa [hset, Finset.mem_singleton] at hmem
  have hp : IsNonbranchingPath 1 [[0, 3]] [([0], .front)] := by
    refine ⟨⟨by decide, ?_, List.isChain_singleton _⟩, by decide⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    simp only [vertices, Finset.mem_sort]
    decide
  have blocked (t : Port) {a : Port} (h : ForcedAcross 1 [[0, 3]] a t) : t.1 = [0] := by
    obtain ⟨_, _, d, hd, hj⟩ := h
    have he := Cslib.Bioinformatics.Assembly.BidirectedDeBruijn.endpoints_mem_vertices hd
    rcases hj with ⟨_, _, hv, _⟩ | ⟨_, _, hv, _⟩
    · exact hv.symm.trans (onlyVertex he.2)
    · exact hv.symm.trans (onlyVertex he.1)
  refine ⟨(maximalPath_iff hp).mpr ⟨?_, ?_⟩, ?_, by decide⟩
  · intro t h
    simp [blocked t h]
  · intro t h
    simp [blocked t h]
  · intro hw
    have he := ((maximalWalk_iff_table (n := 0) hp.1).mp hw).2
    exact (by decide : tableFlanks (stateTable dnaComplement 1 [[0, 3]]) ([0], .back) ≠ true) he

-- Both occurrences in AT put T on the back of canonical A. Looking up the other end
-- reconstructs the same port, not a new vertex or the opposite side.
example : TableCrosses (stateTable dnaComplement 1 [[0, 3]]) ([0], .back) ([0], .back) := by
  exact ⟨3, 3, by decide, by decide, by decide⟩

end DomainsTest.Biology.ComputationalBiology.VertexSideStateAutomaton
