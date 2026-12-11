/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NNIConnectivityTreeBased
import Mathlib.Data.Fintype.Powerset

/-! # Tests for the two-leaf cross-tier counterexample -/

@[expose] public section

open Domains.Biology.Phylogenetics.UnrootedNetwork

-- Both chords occur in the network and neither occurs in its specified support path.
example : twoLeafDiamond.graph.Adj (1 : Fin 6) (3 : Fin 6) ∧
    twoLeafDiamond.graph.Adj (2 : Fin 6) (4 : Fin 6) ∧
    ¬ (SimpleGraph.pathGraph 6).Adj 1 3 ∧ ¬ (SimpleGraph.pathGraph 6).Adj 2 4 := by
  unfold twoLeafDiamond
  decide

-- The parents of this witness's two leaves are not adjacent.
example : ∀ a b : Fin 6, twoLeafDiamond.graph.Adj (0 : Fin 6) a →
    twoLeafDiamond.graph.Adj (5 : Fin 6) b → ¬ twoLeafDiamond.graph.Adj a b := by
  unfold twoLeafDiamond
  decide

-- A legal NNI on the diamond: on (x,a,b,d), exchange xa and bd for xb and ad.
-- The resulting network is the diamond with the two interior vertices a,b exchanged.
example : IsNNI twoLeafDiamond twoLeafDiamond := by
  let p : Fin 4 ↪ Fin 6 :=
    ⟨fun i => if i = 3 then 4 else ⟨i.val, by omega⟩, by decide⟩
  dsimp only [IsNNI, twoLeafDiamond]
  refine ⟨p, Equiv.swap (1 : Fin 6) (2 : Fin 6), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p, SimpleGraph.sup_adj, SimpleGraph.pathGraph_adj, SimpleGraph.fromEdgeSet_adj,
      Function.Embedding.coeFn_mk] <;> decide

-- Expand b (vertex 2) in the diamond to the triangle on 2,3,4. In the expanded
-- graph the Hamiltonian support path still follows the numbering, now from 0 to 7.
private abbrev expandedGraph := SimpleGraph.pathGraph 8 ⊔ SimpleGraph.fromEdgeSet
  (↑({s(1, 5), s(2, 4), s(3, 6)} : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8)))

set_option maxRecDepth 8192 in
private def expandedDiamond : Network 2 where
  order := 8
  graph := expandedGraph
  leaf := ⟨fun i => if i = 0 then 0 else 7, by decide⟩
  two_le := le_rfl
  binary := by simp only [SimpleGraph.ncard_neighborSet]; decide
  proper := by
    simp only [IsProper, Finset.nonempty_iff_ne_empty, expandedGraph, SimpleGraph.sup_adj,
      SimpleGraph.pathGraph_adj, SimpleGraph.fromEdgeSet_adj]
    decide
  treeBased := ⟨SimpleGraph.pathGraph 8, le_sup_left, SimpleGraph.isTree_pathGraph_add_one 7, by
    simp only [SimpleGraph.ncard_neighborSet]; decide⟩

private theorem expands : IsExpansion twoLeafDiamond expandedDiamond := by
  let t : Fin 3 ↪ Fin 8 := ⟨fun i => ⟨i.val + 2, by omega⟩, by decide⟩
  let q (i : Fin 8) : Fin 6 :=
    ⟨if i.val < 2 then i.val else if i.val ≤ 4 then 2 else i.val - 2, by
      split
      · omega
      · split <;> omega⟩
  dsimp only [IsExpansion, twoLeafDiamond, expandedDiamond]
  refine ⟨(2 : Fin 6), by decide, t, q, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [t, q, ExistsUnique, expandedGraph, SimpleGraph.sup_adj,
      SimpleGraph.pathGraph_adj, SimpleGraph.fromEdgeSet_adj] <;> decide

example : Move twoLeafDiamond expandedDiamond ∧ Move expandedDiamond twoLeafDiamond :=
  ⟨Or.inr (Or.inl expands), Or.inr (Or.inr expands)⟩

-- Zero moves really do join a network to itself (unlike the two different tiers).
example : Joined singleEdge singleEdge :=
  ⟨singleEdge, .refl, SimpleGraph.Iso.refl, fun _ => rfl⟩
