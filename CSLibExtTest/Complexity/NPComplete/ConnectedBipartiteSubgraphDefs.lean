/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedBipartiteSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConnectedBipartiteSubgraphInstance) :
    connectedBipartiteSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ ConnectedBipartiteSubgraphFeasible i := by
  simp [connectedBipartiteSubgraphDec, bitDecode_bitEncode]

/-- The edge on two vertices is connected and bipartite. -/
private theorem edge_feasible :
    ConnectedBipartiteSubgraphFeasible ((2, [(0, 1)], 1) : ConnectedBipartiteSubgraphInstance) := by
  refine ⟨[(0, 1)], List.Sublist.refl _, le_rfl, ⟨fun u v => ?_⟩,
    (SimpleGraph.colorable_of_fintype _).mono (by simp)⟩
  have r : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Reachable 0 1 :=
    SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
  fin_cases u <;> fin_cases v
  · rfl
  · exact r
  · exact r.symm
  · rfl

/-- The decision problem accepts the edge with bound `1`. -/
example : connectedBipartiteSubgraphDec (bitEncode ((2, [(0, 1)], 1) :
    ConnectedBipartiteSubgraphInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : ConnectedBipartiteSubgraphInstance) := by
    unfold WellFormed; decide
  simp [connectedBipartiteSubgraphDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Three edges of a triangle form an odd cycle, which is not bipartite. -/
private theorem triangle_infeasible :
    ¬ ConnectedBipartiteSubgraphFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) :
      ConnectedBipartiteSubgraphInstance) := by
  rintro ⟨es, hsub, hlen, -, hbip⟩
  obtain rfl := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  have htop : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
    ext u v
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hcf := hbip.cliqueFree (by decide : 2 < 3)
  rw [htop] at hcf
  exact hcf Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The decision problem rejects the well-formed triangle with bound `3`. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : ConnectedBipartiteSubgraphInstance) ∧
    connectedBipartiteSubgraphDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) :
      ConnectedBipartiteSubgraphInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [connectedBipartiteSubgraphDec, bitDecode_bitEncode, triangle_infeasible]

/-- The subgraph spans every vertex: one edge beside an isolated vertex is not connected. -/
private theorem spanning_infeasible :
    ¬ ConnectedBipartiteSubgraphFeasible ((3, [(0, 1)], 1) :
      ConnectedBipartiteSubgraphInstance) := by
  rintro ⟨es, hsub, hlen, hconn, -⟩
  obtain rfl := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  obtain ⟨p⟩ := hconn.preconnected (2 : Fin 3) 0
  have stay : ∀ {a b : Fin 3} (q : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1)]).Walk a b),
      a = 2 → b = 2 := by
    intro a b q
    induction q with
    | nil => exact id
    | cons h _ ih =>
      rintro rfl
      simp [Cslib.Complexity.Karp.edgeGraph] at h
  exact absurd (stay p rfl) (by decide)

/-- The decision problem rejects the well-formed edge beside an isolated vertex. -/
example : WellFormed ((3, [(0, 1)], 1) : ConnectedBipartiteSubgraphInstance) ∧
    connectedBipartiteSubgraphDec (bitEncode ((3, [(0, 1)], 1) :
      ConnectedBipartiteSubgraphInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [connectedBipartiteSubgraphDec, bitDecode_bitEncode, spanning_infeasible]

/-- With bound `0` the single vertex is a connected bipartite subgraph, but the bound is
malformed. -/
example : ConnectedBipartiteSubgraphFeasible ((1, [], 0) : ConnectedBipartiteSubgraphInstance) ∧
    ¬ WellFormed ((1, [], 0) : ConnectedBipartiteSubgraphInstance) :=
  ⟨⟨[], List.Sublist.refl _, le_rfl, ⟨fun u v => by rw [Subsingleton.elim u v]⟩,
    (SimpleGraph.colorable_of_fintype _).mono (by simp)⟩, by unfold WellFormed; decide⟩

/-- Malformed: a bound above the number of edges. -/
example : ¬ WellFormed ((2, [(0, 1)], 2) : ConnectedBipartiteSubgraphInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : connectedBipartiteSubgraphDec [true] = false := by
  have h : bitDecode (α := ConnectedBipartiteSubgraphInstance) [true] = none := rfl
  simp [connectedBipartiteSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
