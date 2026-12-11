/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MinimumKConnectedSubgraph (MinimumKConnectedSubgraphInstance Graph WellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumKConnectedSubgraphInstance) :
    minimumKEdgeConnectedSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumKEdgeConnectedSubgraphFeasible i := by
  simp [minimumKEdgeConnectedSubgraphDec, bitDecode_bitEncode]

/-- The graph of the single edge `0 - 1` has that one edge. -/
private theorem edgeSet_edge :
    (Graph ((2, [(0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance)).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The single edge `0 - 1` is `1`-edge-connected with one edge. -/
example :
    minimumKEdgeConnectedSubgraphDec
        (bitEncode ((2, [(0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Graph _, le_rfl,
    by rw [edgeSet_edge, Set.ncard_singleton], ?_⟩
  refine SimpleGraph.isEdgeConnected_one.2 fun u v => ?_
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- A connected spanning subgraph of three vertices needs two edges, so a budget of one edge is
rejected. -/
example :
    WellFormed ((3, [(0, 1), (1, 2)], 1, 1) : MinimumKConnectedSubgraphInstance) ∧
      minimumKEdgeConnectedSubgraphDec
        (bitEncode ((3, [(0, 1), (1, 2)], 1, 1) : MinimumKConnectedSubgraphInstance)) =
          false := by
  have hf : ¬ MinimumKEdgeConnectedSubgraphFeasible
      ((3, [(0, 1), (1, 2)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    rintro ⟨H, -, hB, hc⟩
    have hconn : H.Connected :=
      ⟨SimpleGraph.isEdgeConnected_one.1 (by simpa using hc)⟩
    have hB' : H.edgeSet.ncard ≤ 1 := hB
    have := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  exact ⟨by unfold WellFormed; decide,
    by simp [minimumKEdgeConnectedSubgraphDec, bitDecode_bitEncode, hf]⟩

/-- An edge listed in both orientations is malformed. -/
example :
    minimumKEdgeConnectedSubgraphDec
        (bitEncode ((2, [(0, 1), (1, 0)], 1, 1) : MinimumKConnectedSubgraphInstance)) =
          false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKEdgeConnectedSubgraphDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumKEdgeConnectedSubgraphDec [true] = false := by
  have h : bitDecode (α := MinimumKConnectedSubgraphInstance) [true] = none := rfl
  simp [minimumKEdgeConnectedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
