/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Maximal path supports in graphs of maximum degree two -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A vertex set is the support of a simple path if it consists exactly of the vertices of
one walk without repeated vertices. A length-zero walk gives a singleton, never the empty set.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403
(path formulation on the arc-adjacency graph). -/
def IsPathSupport (s : Set V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.toSubgraph.verts = s

variable {G}

private theorem pathSupport_subset_component {s : Set V} (hs : G.IsPathSupport s)
    {x : V} (hx : x ∈ s) : s ⊆ (G.connectedComponentMk x).supp := by
  obtain ⟨u, v, p, _, rfl⟩ := hs
  intro y hy
  exact ConnectedComponent.sound (Walk.reachable_of_mem_support (w := p) (p.mem_verts_toSubgraph.mp hy)
    (p.mem_verts_toSubgraph.mp hx))

private theorem closed_pathSupport [Finite V] (h₂ : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {s : Set V} (hs : Maximal G.IsPathSupport s) {x y : V} (hx : x ∈ s)
    (hxy : G.Adj x y) : y ∈ s := by
  obtain ⟨⟨a, b, p, hp, rfl⟩, hmax⟩ := hs
  by_contra hy
  have hn := fun (hm : y ∈ p.support) => hy (p.mem_verts_toSubgraph.mpr hm)
  by_cases hxa : x = a
  · subst x
    let q := p.cons hxy.symm
    have hsub : p.toSubgraph.verts ⊆ q.toSubgraph.verts := by
      intro z hz
      exact q.mem_verts_toSubgraph.mpr (List.mem_cons_of_mem _ (p.mem_verts_toSubgraph.mp hz))
    exact hy (hmax ⟨y, b, q, hp.cons hn, rfl⟩ hsub (q.mem_verts_toSubgraph.mpr q.start_mem_support))
  by_cases hxb : x = b
  · subst x
    let q := p.concat hxy
    have hsub : p.toSubgraph.verts ⊆ q.toSubgraph.verts := by
      intro z hz
      apply q.mem_verts_toSubgraph.mpr
      simp only [q, Walk.support_concat, List.mem_append, List.mem_singleton]
      exact Or.inl (p.mem_verts_toSubgraph.mp hz)
    exact hy (hmax ⟨a, y, q, hp.concat hn hxy, rfl⟩ hsub (q.mem_verts_toSubgraph.mpr q.end_mem_support))
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp hx)
  have hzero : i ≠ 0 := fun h => hxa (hi.symm.trans (h ▸ p.getVert_zero))
  have hlt : i < p.length := lt_of_le_of_ne hil (fun h => hxb (hi.symm.trans (h ▸ p.getVert_length)))
  have hdeg := hp.ncard_neighborSet_toSubgraph_internal_eq_two hzero hlt
  rw [hi] at hdeg
  have he := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    ((h₂ x).trans hdeg.ge)
  exact hy (p.toSubgraph.neighborSet_subset_verts x (he.symm ▸ hxy))

/-- In a finite simple graph where each vertex has at most two neighbors, the inclusion-maximal
supports of simple paths are exactly the vertex sets of connected components. The assertion
concerns the support, not the choice of starting point, direction or ordering.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.2, https://doi.org/10.1137/19M1297403
(general maximum-degree-two formulation derived here). -/
theorem maximal_isPathSupport_iff [Finite V] (h₂ : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {s : Set V} : Maximal G.IsPathSupport s ↔ ∃ c : G.ConnectedComponent, c.supp = s := by
  classical
  have eqComp {t : Set V} (ht : Maximal G.IsPathSupport t) {a : V} (ha : a ∈ t) :
      t = (G.connectedComponentMk a).supp := by
    apply Set.Subset.antisymm (pathSupport_subset_component ht.1 ha)
    intro z hz
    have h := (G.reachable_iff_reflTransGen a z).mp
      (ConnectedComponent.exact ((G.connectedComponentMk a).mem_supp_iff z |>.mp hz).symm)
    induction h with
    | refl => exact ha
    | tail _ hxy ih => exact closed_pathSupport h₂ ht ih hxy
  constructor
  · intro h
    obtain ⟨a, b, p, _, he⟩ := h.1
    exact ⟨_, (eqComp h (he ▸ p.mem_verts_toSubgraph.mpr p.start_mem_support)).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := c.nonempty_supp
    let P : Set (Set V) := {t | G.IsPathSupport t ∧ x ∈ t}
    have hsing : G.IsPathSupport {x} := ⟨x, x, .nil, .nil, by ext; simp⟩
    obtain ⟨t, ht, hm⟩ := (Set.toFinite P).exists_maximal ⟨{x}, hsing, Set.mem_singleton x⟩
    have hmax : Maximal G.IsPathSupport t := ⟨ht.1, fun _ hu htu => hm ⟨hu, htu ht.2⟩ htu⟩
    rw [eqComp hmax ht.2, (c.mem_supp_iff x).mp hx] at hmax
    exact hmax

end SimpleGraph
