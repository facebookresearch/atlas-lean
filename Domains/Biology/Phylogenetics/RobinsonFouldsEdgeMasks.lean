/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreesDefs

/-!
# Certified edge sides for Robinson–Foulds distance

In a tree, removing an edge divides the vertices into two sides. A mask can
certify an oriented side without computing shortest paths: it separates the
edge's endpoints and is constant along every other edge. The following results
relate this certificate to the distance comparison in `splitSides`.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **A local certificate for the side of an oriented edge.**
An oriented mask for the side containing `v` after the edge `uv` is removed.

Source: introduced here. -/
structure EdgeSide {V : Type*} (G : SimpleGraph V) (u v : V) (A : Set V) : Prop where
  excludes_start : u ∉ A
  includes_end : v ∈ A
  other_edge : ∀ {a b : V}, G.Adj a b → s(a, b) ≠ s(u, v) → (a ∈ A ↔ b ∈ A)

private theorem EdgeSide.compl {V : Type*} {G : SimpleGraph V} {u v : V} {A : Set V}
    (h : EdgeSide G u v A) : EdgeSide G v u Aᶜ := by
  refine ⟨fun hv => hv h.includes_end, h.excludes_start, fun ha hn => ?_⟩
  exact not_congr (h.other_edge ha (by rwa [Sym2.eq_swap (a := u) (b := v)]))

private theorem EdgeSide.dist_lt_length_of_cross {V : Type*} {G : SimpleGraph V} {u v : V}
    {A : Set V} (h : EdgeSide G u v A) (hg : G.Connected) {a b : V} (p : G.Walk a b) :
    a ∈ A → b ∉ A → G.dist a v < p.length := by
  induction p with
  | nil => exact fun ha hb => (hb ha).elim
  | @cons a w b haw p ih =>
    intro ha hb
    by_cases hw : w ∈ A
    · have hit := ih hw hb
      have htri := hg.dist_triangle (u := a) (v := w) (w := v)
      rw [G.dist_eq_one_iff_adj.mpr haw] at htri
      rw [SimpleGraph.Walk.length_cons]
      omega
    · have hs : s(a, w) = s(u, v) := by
        by_contra he
        exact hw ((h.other_edge haw he).mp ha)
      rcases Sym2.eq_iff.mp hs with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact (h.excludes_start (hu ▸ ha)).elim
      · have hz : G.dist a v = 0 := by rw [hv, SimpleGraph.dist_self]
        rw [hz, SimpleGraph.Walk.length_cons]
        exact Nat.zero_lt_succ _

/-- **A verified side is precisely the nearer side.**
On a connected graph, a verified side is exactly the set of vertices closer to `v`
than to `u`.

Source: derived here. -/
theorem EdgeSide.mem_iff_dist_lt {V : Type*} {G : SimpleGraph V} {u v : V} {A : Set V}
    (h : EdgeSide G u v A) (hg : G.Connected) (a : V) : a ∈ A ↔ G.dist a v < G.dist a u := by
  constructor
  · intro ha
    obtain ⟨p, hp⟩ := hg.exists_walk_length_eq_dist a u
    exact hp ▸ h.dist_lt_length_of_cross hg p ha h.excludes_start
  · intro hd
    by_contra ha
    obtain ⟨p, hp⟩ := hg.exists_walk_length_eq_dist a v
    have hr := h.compl.dist_lt_length_of_cross hg p ha (fun hv => hv h.includes_end)
    exact hd.not_gt (hp ▸ hr)

/-- **Every edge of a tree has its verified side.**
In any tree, the vertices connected to `v` after removing `uv` form a verified side.

Source: derived here. -/
theorem exists_edgeSide_of_isTree {V : Type*} {G : SimpleGraph V}
    (ht : G.IsTree) {u v : V} (huv : G.Adj u v) : ∃ A : Set V, EdgeSide G u v A := by
  let H := G.deleteEdges {s(u, v)}
  let A : Set V := {w | H.Reachable w v}
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic huv
  refine ⟨A, SimpleGraph.isBridge_iff.mp hb, SimpleGraph.Reachable.rfl, ?_⟩
  intro a b hab hn
  have hh : H.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, hn⟩
  exact ⟨fun ha => hh.reachable.symm.trans ha, fun hb => hh.reachable.trans hb⟩

/-- **Verified masks enumerate the actual split sides.**
When every directed edge has a verified Boolean mask, restricting those masks to the
labeled vertices gives exactly the original finite set of split sides.

Source: derived here. -/
theorem splitSides_eq_verified_masks {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.Connected) (label : X → V)
    (mask : V × V → V → Bool)
    (h : ∀ e : V × V, G.Adj e.1 e.2 → EdgeSide G e.1 e.2 {a | mask e a = true}) :
    splitSides G label =
      ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V => G.Adj e.1 e.2).image
        fun e => Finset.univ.filter fun x => mask e (label x) = true := by
  classical
  have he (e : V × V) (he : G.Adj e.1 e.2) :
      (Finset.univ.filter fun x => G.dist (label x) e.2 < G.dist (label x) e.1) =
        Finset.univ.filter (fun x => mask e (label x) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((h e he).mem_iff_dist_lt hg (label x)).symm
  ext S
  simp only [splitSides, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ha, rfl⟩
    exact ⟨e, ha, (he e ha).symm⟩
  · rintro ⟨e, ha, rfl⟩
    exact ⟨e, ha, he e ha⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
