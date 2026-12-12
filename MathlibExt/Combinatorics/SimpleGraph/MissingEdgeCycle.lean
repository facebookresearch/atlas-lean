/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A cycle with a prescribed edge outside a spanning subgraph

A path in the spanning subgraph closes up with the missing edge without using a second missing
edge. The spanning subgraph need not itself be a tree.
-/

@[expose] public section

namespace SimpleGraph

/-- Let `H ≤ G` be simple graphs on the same vertex type and `uv` an edge in `G` but not in `H`.
If `u` and `v` are joined in `H`, there is a simple cycle in `G` based at `u` that traverses `uv`
and has no other edges outside `H`. No finiteness assumption is needed.

Sources: R. Diestel, *Graph Theory*, 5th ed., §1.5 (fundamental cycles); the path proof also
works when the given spanning subgraph has cycles of its own. -/
theorem exists_cycle_with_only_missingEdge {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    {u v : V} (huv : G.Adj u v) (hmiss : ¬ H.Adj u v) (hpath : H.Reachable v u) :
    ∃ p : G.Walk u u, p.IsCycle ∧ s(u, v) ∈ p.edges ∧
      ∀ e ∈ p.edges, e = s(u, v) ∨ e ∈ H.edgeSet := by
  obtain ⟨q, hq⟩ := hpath.exists_isPath
  let w := q.mapLe hHG
  have he : w.edges = q.edges := q.edges_mapLe_eq_edges hHG
  refine ⟨.cons huv w, (Walk.cons_isCycle_iff w huv).mpr ⟨hq.mapLe _, ?_⟩, by simp, ?_⟩
  · rw [he]
    exact fun hm => hmiss (H.mem_edgeSet.mp (q.edges_subset_edgeSet hm))
  · intro e h
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (q.edges_subset_edgeSet (he ▸ h))

/-- For a walk in a simple graph, any two vertices on its support remain connected after the
deletion of any single edge not traversed by the walk. The walk need not be closed or simple.

Sources: R. Diestel, *Graph Theory*, 5th ed., §1.3 (walks and connectedness); derived here. -/
theorem Walk.reachable_deleteEdge_of_mem_support {V : Type*} {G : SimpleGraph V} {a b x y : V}
    (p : G.Walk a b) (hx : x ∈ p.support) (hy : y ∈ p.support) {e : Sym2 V} (he : e ∉ p.edges) :
    (G.deleteEdges {e}).Reachable x y := by
  let q := p.transfer (G.deleteEdges {e}) (fun f hf => by
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet hf, fun heq => he (heq ▸ hf)⟩)
  have hs : q.support = p.support := p.support_transfer ..
  exact q.reachable_of_mem_support (hs ▸ hx) (hs ▸ hy)

private theorem last_exit {V : Type*} {G : SimpleGraph V} (S : Set V) {x y : V}
    (p : G.Walk x y) (visit : ∃ z ∈ p.support, z ∈ S) (hEnd : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable v y := by
  induction p with
  | nil =>
    obtain ⟨z, hz, hs⟩ := visit
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hEnd (hz ▸ hs)).elim
  | @cons i j k h w ih =>
    by_cases tailVisit : ∃ z ∈ w.support, z ∈ S
    · exact ih tailVisit hEnd
    have hi : i ∈ S := by
      obtain ⟨z, hz, hs⟩ := visit
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hs
      · exact (tailVisit ⟨_, hz, hs⟩).elim
    have hj : j ∉ S := fun h => tailVisit ⟨_, w.start_mem_support, h⟩
    refine ⟨i, hi, j, hj, h, ?_⟩
    apply w.reachable_deleteEdge_of_mem_support w.start_mem_support w.end_mem_support
    exact fun he => tailVisit ⟨_, w.fst_mem_support_of_mem_edges he, hi⟩

/-- Suppose two walks of a simple graph have disjoint vertex supports and their starting points
are connected. There is an edge `uv` with `u` on the first walk and `v` off it such that after
deleting `uv`, `u` still reaches the entire first walk and `v` still reaches the entire second.
If `uv` is a bridge, the two walks therefore lie on opposite sides of its cut.

Sources: R. Diestel, *Graph Theory*, 5th ed., §1.4 (connectedness and cuts); derived here by
taking the last exit from the first support on a walk between the starting points. -/
theorem Walk.exists_exit_between_disjoint_supports {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d) (hdis : ∀ v ∈ p.support, v ∉ q.support)
    (hpath : G.Reachable a c) : ∃ u ∈ p.support, ∃ v ∉ p.support, G.Adj u v ∧
      (∀ x ∈ p.support, (G.deleteEdges {s(u, v)}).Reachable u x) ∧
      ∀ y ∈ q.support, (G.deleteEdges {s(u, v)}).Reachable v y := by
  obtain ⟨w⟩ := hpath
  obtain ⟨u, hu, v, hv, huv, hvc⟩ := last_exit {x | x ∈ p.support} w
    ⟨a, w.start_mem_support, p.start_mem_support⟩ (fun h => hdis c h q.start_mem_support)
  exact ⟨u, hu, v, hv, huv,
    fun x hx => p.reachable_deleteEdge_of_mem_support hu hx (fun he => hv
      (p.snd_mem_support_of_mem_edges he)), fun y hy => hvc.trans
        (q.reachable_deleteEdge_of_mem_support q.start_mem_support hy
          (fun he => hdis u hu (q.fst_mem_support_of_mem_edges he)))⟩

/-- On a closed walk of length three in a simple graph, any two distinct vertices in its support
are adjacent: the walk consists of the three sides of a triangle.

Sources: R. Diestel, *Graph Theory*, 5th ed., §1.3 (cycles and triangles). -/
theorem Walk.adj_of_mem_length_three {V : Type*} {G : SimpleGraph V} {a x y : V}
    (p : G.Walk a a) (hl : p.length = 3) (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : x ≠ y) :
    G.Adj x y := by
  match p with
  | .nil => simp at hl
  | .cons _ .nil => simp at hl
  | .cons _ (.cons _ .nil) => simp at hl
  | .cons h₁ (.cons h₂ (.cons h₃ .nil)) =>
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | assumption | exact h₁.symm | exact h₂.symm | exact h₃.symm | exact (hxy rfl).elim
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp only [Walk.length_cons] at hl; omega

end SimpleGraph
