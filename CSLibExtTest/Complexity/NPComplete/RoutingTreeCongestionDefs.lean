/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RoutingTreeCongestionDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MetaMathlibExt.Complexity.NPComplete.RoutingTreeCongestion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining (IsBinaryPhylogeneticTree)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RoutingTreeCongestionInstance) :
    routingTreeCongestionDec (bitEncode i) = true ↔ WellFormed i ∧ RoutingTreeCongestionFeasible i := by
  simp [routingTreeCongestionDec, bitDecode_bitEncode]

/-- The complete graph on two vertices is a binary phylogenetic tree with its two vertices as
taxa. -/
private theorem isBinaryPhylogeneticTree_top :
    IsBinaryPhylogeneticTree (⊤ : SimpleGraph (Fin 2)) (id : Fin 2 → Fin 2) := by
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.2 ⟨SimpleGraph.connected_top, ?_⟩,
    Function.injective_id, fun v => ?_, fun v hv => absurd ⟨v, rfl⟩ hv⟩
  · rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp
  · simp [SimpleGraph.complete_graph_degree]

/-- Two vertices and no edges route nothing: congestion `0`. -/
example :
    routingTreeCongestionDec (bitEncode (([0, 1], [], 0) : RoutingTreeCongestionInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 2, ⊤, id,
    by convert isBinaryPhylogeneticTree_top, fun x y _ => by simp [routedWeight]⟩

/-- A vertex list other than `[0, 1, …, n - 1]` is malformed, although the same routing tree
works. -/
example :
    RoutingTreeCongestionFeasible (([1, 0], [], 0) : RoutingTreeCongestionInstance) ∧
      routingTreeCongestionDec (bitEncode (([1, 0], [], 0) : RoutingTreeCongestionInstance)) =
        false := by
  have hw : ¬ WellFormed (([1, 0], [], 0) : RoutingTreeCongestionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨2, ⊤, id, by convert isBinaryPhylogeneticTree_top, fun x y _ => by simp [routedWeight]⟩,
    by simp [routingTreeCongestionDec, bitDecode_bitEncode, hw]⟩

/-- An edge listed in both orientations, and a self-loop, are malformed. -/
example :
    ¬ WellFormed (([0, 1], [((0, 1), 1), ((1, 0), 1)], 0) : RoutingTreeCongestionInstance) ∧
      ¬ WellFormed (([0, 1], [((1, 1), 1)], 0) : RoutingTreeCongestionInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : routingTreeCongestionDec [true] = false := by
  have h : bitDecode (α := RoutingTreeCongestionInstance) [true] = none := rfl
  simp [routingTreeCongestionDec, h]

end MetaMathlibExt.Complexity.NPComplete.RoutingTreeCongestion
