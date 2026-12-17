/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The path hull of a marked family in a tree

Pruning a tree to marked vertices retains the union of the paths between pairs of marks.
An unmarked vertex in that union is internal on at least one such path.
-/

@[expose] public section

namespace SimpleGraph

variable {V ι : Type*} {G : SimpleGraph V}

/-- For a graph `G` and a family of vertices `L`, the path hull is the set of vertices `v`
on shortest paths between marks: for some `i,j`, there are walks from `L i` to `v` and from
`v` to `L j`, and `dist (L i) v + dist v (L j) = dist (L i) (L j)`. Reachability excludes
spurious distance equalities between disconnected vertices.

Sources: Chernomor, von Haeseler and Minh (2016), Background (pruning); metric formulation
and results derived here, https://doi.org/10.1093/sysbio/syw037. -/
def pathHull (G : SimpleGraph V) (L : ι → V) : Set V :=
  {v | ∃ i j, G.Reachable (L i) v ∧ G.Reachable v (L j) ∧
    G.dist (L i) v + G.dist v (L j) = G.dist (L i) (L j)}

/-- Every marked vertex of any graph belongs to the path hull of the marking family, taking
both endpoints to be that mark.

Sources: derived here from the definition of `pathHull`. -/
theorem mem_pathHull_self (L : ι → V) (i : ι) : L i ∈ G.pathHull L :=
  ⟨i, i, .rfl, .rfl, by simp⟩

private theorem path_length_dist (hG : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    p.length = G.dist a b := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a b
  have he : p = q := congrArg Subtype.val
    ((hG.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)
  exact he ▸ hlen

/-- Along a simple path `p` between vertices `a,b` in a tree, a vertex `v` belongs to the path
exactly when the distances from `a` to `v` and `v` to `b` sum to the distance from `a` to `b`.

Sources: derived here by uniqueness of simple paths in a tree. -/
theorem IsTree.mem_support_iff_dist_add (hG : G.IsTree) {a b v : V}
    (p : G.Walk a b) (hp : p.IsPath) :
    v ∈ p.support ↔ G.dist a v + G.dist v b = G.dist a b := by
  constructor
  · intro hv
    obtain ⟨q, r, hq, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hv
    rw [← path_length_dist hG q hq, ← path_length_dist hG r hr,
      ← path_length_dist hG (q.append r) hp, Walk.length_append]
  · intro hv
    obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist a v
    obtain ⟨r, hr⟩ := hG.connected.exists_walk_length_eq_dist v b
    have hqr := (q.append r).isPath_of_length_eq_dist (by rw [Walk.length_append, hq, hr, hv])
    have he : p = q.append r := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q.append r, hqr⟩)
    rw [he, Walk.mem_support_append_iff]
    exact Or.inl q.end_mem_support

private theorem path_in_hull (hG : G.IsTree) (L : ι → V) (i j : ι)
    {p : G.Walk (L i) (L j)} (hp : p.IsPath) : ∀ w ∈ p.support, w ∈ G.pathHull L :=
  fun w hw => ⟨i, j, hG.connected _ w, hG.connected w _, (hG.mem_support_iff_dist_add p hp).mp hw⟩

/-- In a tree, the graph induced on the path hull of a nonempty family of marked vertices
is a tree.

Sources: derived here by joining each hull vertex to a mark along a subpath. -/
theorem IsTree.induce_pathHull (hG : G.IsTree) [Nonempty ι] (L : ι → V) :
    (G.induce (G.pathHull L)).IsTree := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let root : G.pathHull L := ⟨L i₀, mem_pathHull_self L i₀⟩
  let _ : Nonempty (G.pathHull L) := ⟨root⟩
  have conn (v : G.pathHull L) : (G.induce (G.pathHull L)).Reachable root v := by
    obtain ⟨i, j, -, -, hv⟩ := v.2
    obtain ⟨q, hq⟩ := hG.connected.exists_isPath (L i₀) (L i)
    obtain ⟨p, hp⟩ := hG.connected.exists_isPath (L i) (L j)
    have hm := (hG.mem_support_iff_dist_add p hp).mpr hv
    let w := p.takeUntil v.val hm
    exact (q.induce _ (path_in_hull hG L i₀ i hq)).reachable.trans
      (w.induce _ (fun a ha => path_in_hull hG L i j hp a
        (p.support_takeUntil_subset_support hm ha))).reachable
  exact ⟨⟨fun v w => (conn v).symm.trans (conn w)⟩, hG.isAcyclic.induce _⟩

/-- In a tree, the distance between two vertices of a connected induced subgraph is the same
in that subgraph as in the original tree.

Sources: derived here by embedding the unique simple path. -/
theorem IsTree.dist_induce_of_connected (hG : G.IsTree) {s : Set V} (hs : (G.induce s).Connected)
    (x y : s) : (G.induce s).dist x y = G.dist x.val y.val := by
  obtain ⟨p, hp, hl⟩ := hs.exists_path_of_dist x y
  let f : G.induce s →g G := (Embedding.induce s).toHom
  exact hl.symm.trans ((p.length_map f).symm.trans
    (path_length_dist hG (p.map f) (hp.map Subtype.val_injective)))

attribute [local instance low] Classical.propDecidable

/-- In a finite tree with a family of marked vertices `L`, a vertex of the hull which is not
a mark has at least two neighbours in the induced hull graph.

Sources: derived here from the two neighbours of an interior vertex of a simple path. -/
theorem IsTree.two_le_degree_pathHull_of_not_marked [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsTree) (L : ι → V)
    (v : G.pathHull L) (hv : ∀ i, v.val ≠ L i) :
    2 ≤ (G.induce (G.pathHull L)).degree v := by
  classical
  obtain ⟨i, j, -, -, h⟩ := v.2
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath (L i) (L j)
  obtain ⟨k, he, hk⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((hG.mem_support_iff_dist_add p hp).mpr h)
  have hk₀ : k ≠ 0 := by rintro rfl; exact hv i (he.symm.trans p.getVert_zero)
  have hk₁ : k ≠ p.length := by rintro rfl; exact hv j (he.symm.trans p.getVert_length)
  let w (n : ℕ) : G.pathHull L :=
    ⟨p.getVert n, path_in_hull hG L i j hp _ (p.getVert_mem_support n)⟩
  have hb : (G.induce (G.pathHull L)).Adj v (w (k - 1)) := by
    change G.Adj v.val (p.getVert _)
    rw [← he, ← show k - 1 + 1 = k by omega]
    simpa using (p.adj_getVert_succ (i := k - 1) (by omega)).symm
  have ha : (G.induce (G.pathHull L)).Adj v (w (k + 1)) := by
    change G.Adj v.val (p.getVert _)
    rw [← he]; exact p.adj_getVert_succ (by omega)
  have hn : w (k - 1) ≠ w (k + 1) := by
    intro eq
    have := hp.getVert_injOn (x₁ := k - 1) (x₂ := k + 1) (by change k - 1 ≤ p.length; omega)
      (by change k + 1 ≤ p.length; omega) (congrArg Subtype.val eq)
    omega
  exact Finset.one_lt_card.mpr ⟨_, (mem_neighborFinset _ _ _).mpr hb, _,
    (mem_neighborFinset _ _ _).mpr ha, hn⟩

end SimpleGraph
