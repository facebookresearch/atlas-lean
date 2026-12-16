/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreesDefs

/-!
# Tree shape certificates for Robinson–Foulds distance

A root and a table of strictly decreasing parent ranks certify connectedness.
The edge count then certifies that the graph is a tree. Shortest paths give
ranks bounded by the number of vertices in every finite tree.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **A bounded local certificate for tree shape.**
The rank table is vertex-bounded. Every nonroot can step along an edge to a smaller rank.
The undirected edge count is one fewer than the vertex count.

Source: introduced here. -/
structure IsTreeShape (t : TreeCode) (root : Fin t.1.length) (depth : Fin t.1.length → ℕ)
    (parent : Fin t.1.length → Fin t.1.length) : Prop where
  depth_bound : ∀ v, depth v < t.1.length
  parent_step : ∀ v, v ≠ root → (graph t).Adj v (parent v) ∧ depth (parent v) < depth v
  edges : (graph t).edgeFinset.card + 1 = t.1.length

private theorem connected_of_lower_parent {V : Type*} {G : SimpleGraph V} (root : V)
    (depth : V → ℕ) (parent : V → V)
    (step : ∀ v, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) : G.Connected := by
  have h (k : ℕ) : ∀ v, depth v = k → G.Reachable v root := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      by_cases he : v = root
      · subst v
        exact SimpleGraph.Reachable.rfl
      · obtain ⟨ha, hb⟩ := step v he
        exact ha.reachable.trans (ih _ (hb.trans_eq hv) _ rfl)
  let hnonempty : Nonempty V := ⟨root⟩
  exact ⟨fun a b => (h (depth a) a rfl).trans (h (depth b) b rfl).symm⟩

/-- **A verified shape is a graph-theoretic tree.**
A verified tree shape certifies exactly the graph-theoretic tree requirement.

Source: derived here. -/
theorem IsTreeShape.isTree {t : TreeCode} {root : Fin t.1.length} {depth : Fin t.1.length → ℕ}
    {parent : Fin t.1.length → Fin t.1.length} (h : IsTreeShape t root depth parent) :
    (graph t).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected_of_lower_parent root depth parent h.parent_step, ?_⟩
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Fintype.card_fin] using h.edges

private theorem exists_adj_smaller_dist {V : Type*} {G : SimpleGraph V} (h : G.Connected)
    {v root : V} (hne : v ≠ root) : ∃ u, G.Adj v u ∧ G.dist u root < G.dist v root := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q =>
    refine ⟨b, hab, ?_⟩
    rw [← hp, SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (G.dist_le q)

/-- **Every original tree has a bounded parent certificate.**
Every valid unrooted tree admits a bounded parent certificate, also for a single vertex
and with no restriction on internal degrees.

Source: derived here. -/
theorem exists_isTreeShape_of_isTree {t : TreeCode} (h : (graph t).IsTree) :
    ∃ (root : Fin t.1.length) (depth : Fin t.1.length → ℕ)
      (parent : Fin t.1.length → Fin t.1.length), IsTreeShape t root depth parent := by
  classical
  obtain ⟨root⟩ := h.connected.nonempty
  let depth (v : Fin t.1.length) := (graph t).dist v root
  have hstep (v : Fin t.1.length) : ∃ u,
      v ≠ root → (graph t).Adj v u ∧ depth u < depth v := by
    by_cases hv : v = root
    · exact ⟨root, fun hnr => (hnr hv).elim⟩
    · obtain ⟨u, hu⟩ := exists_adj_smaller_dist h.connected hv
      exact ⟨u, fun _ => hu⟩
  choose parent hp using hstep
  refine ⟨root, depth, parent, ?_, hp, ?_⟩
  · intro v
    obtain ⟨p, hp, hlen⟩ := h.connected.exists_path_of_dist v root
    change (graph t).dist v root < t.1.length
    rw [← hlen]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hp.length_lt_natCard
  · have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Fintype.card_fin] using hc

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
