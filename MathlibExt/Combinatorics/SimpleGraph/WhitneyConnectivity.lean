/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity

/-!
# Whitney's connectivity inequalities

We compare vertex connectivity, edge connectivity and minimum degree at each natural threshold.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

-- Deleting one edge costs at most one unit of vertex connectivity.
private theorem vertexConnected_delete_singleton (hG : G.IsVertexConnected (k + 1)) (e : Sym2 V) :
    (G.deleteEdges {e}).IsVertexConnected k := by
  classical
  have hn := hG.card_gt
  refine ⟨by omega, fun S hS ↦ ?_⟩
  induction e using Sym2.ind with | _ a b
  obtain rfl | hab := eq_or_ne a b
  · simpa using hG.connected_induce_compl S (by omega)
  -- Avoiding either endpoint makes deletion of the edge invisible.
  let T (x : V) : Set V := (↑(insert x S) : Set V)ᶜ
  have patch (x y : V) : ((G.deleteEdges {s(x, y)}).induce (T x)).Preconnected := by
    have eqn : (G.deleteEdges {s(x, y)}).induce (T x) = G.induce (T x) := by
      ext u v
      have avoid (w : T x) : (w : V) ≠ x := fun h ↦ w.property (Finset.mem_insert.mpr (.inl h))
      simp [deleteEdges_adj, avoid u, avoid v]
    rw [eqn]
    exact (hG.connected_induce_compl (insert x S)
      ((Finset.card_insert_le x S).trans_lt (Nat.succ_lt_succ hS))).preconnected
  -- The two patches cover the surviving vertices and have a vertex in common.
  have hcover : T a ∪ T b = (S : Set V)ᶜ := by
    ext v
    simp [T]
    grind
  rw [← hcover]
  refine induce_union_connected (patch a b) (Sym2.eq_swap ▸ patch b a) ?_
  have hlt : (insert a (insert b S)).card < Fintype.card V := by
    have := Finset.card_insert_le a (insert b S)
    have := Finset.card_insert_le b S
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (insert a (insert b S))ᶜ.card by
    rw [Finset.card_compl]; omega)
  simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hz
  exact ⟨z, by simpa [T] using And.intro ⟨hz.1, hz.2.2⟩ ⟨hz.2.1, hz.2.2⟩⟩

private theorem edgeConnected_of_vertexConnected (hG : G.IsVertexConnected k) :
    G.IsEdgeConnected k := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    obtain rfl | hk := eq_or_ne k 0
    · simpa using (hG.connected (by decide)).preconnected
    rw [Nat.cast_succ, isEdgeConnected_add_one (by exact_mod_cast hk)]
    exact fun e ↦ ih (vertexConnected_delete_singleton hG e)

/-- **Whitney's connectivity inequalities.** Let $G$ be a finite simple graph with at least two
vertices, and let $k$ be a natural number. If $G$ is $k$-vertex-connected, then it is
$k$-edge-connected; if it is $k$-edge-connected, then its minimum degree is at least $k$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 1.4.2, p. 12.
- D. Korándi, *Graph Theory 2018 – EPFL – Lecture Notes*, Lecture 9, §2,
  [Proposition 9.57, p. 33](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/GT-LectureNotes-1.pdf#page=33),
  stated there as $\kappa(G)\le\kappa'(G)\le\delta(G)$ for the connectivity $\kappa(G)$, the
  edge-connectivity $\kappa'(G)$ and the minimum degree $\delta(G)$ of $G$; the form for each $k$
  is derived here. -/
theorem whitney_connectivity_inequalities (G : SimpleGraph V) [Nontrivial V] [DecidableRel G.Adj]
    (k : ℕ) : (G.IsVertexConnected k → G.IsEdgeConnected k) ∧
      (G.IsEdgeConnected k → k ≤ G.minDegree) :=
  ⟨edgeConnected_of_vertexConnected, fun hG ↦ G.le_minDegree_of_forall_le_degree k
    fun v ↦ ENat.natCast_le_natCast.mp (hG.le_degree (u := v))⟩

end SimpleGraph
