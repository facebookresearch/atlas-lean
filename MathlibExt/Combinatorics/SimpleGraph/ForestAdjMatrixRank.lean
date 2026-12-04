/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of the adjacency matrix of a forest

For a finite acyclic simple graph `G` and a field `K`, the rank of the adjacency matrix of `G`
over `K` is twice the vertex cover number of `G`.

## Main results

* `SimpleGraph.IsAcyclic.rank_adjMatrix`: if `G` is acyclic, then
  `(G.adjMatrix K).rank = 2 * G.vertexCoverNum`.

The proof is by induction on the number of edges. A forest with an edge has a leaf `v`; let `u`
be its only neighbor. Deleting the edges at `u` lowers the vertex cover number by one, as
some minimum vertex cover contains `u`, and it lowers the rank by two: the column of `v` is the
unit vector at `u`, the column of `u` has entry `1` at `v` and `0` at `u`, and every other column
changes by a multiple of the column of `v`. Ibrahim and Moore (arXiv:2512.19939, Theorem 2.6)
prove the case of intersection graphs of chord diagrams over `ℤ/2` by a similar induction on
leaves.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite acyclic graph with an edge has a leaf: a vertex `v` with exactly one neighbor `u`,
namely the last vertex of a longest path. -/
private lemma IsAcyclic.exists_leaf [Finite V] (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ u v, ∀ w, G.Adj v w ↔ w = u := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by
    by_contra! h
    exact hne (eq_bot_iff_forall_not_adj.mpr h)
  have : Nonempty V := ⟨x⟩
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬p.Nil := by
    intro h
    have := hmax x y (Walk.cons hxy Walk.nil) (by simp [hxy.ne])
    simp [Walk.length_eq_zero_iff.mpr h] at this
  refine ⟨p.penultimate, b, fun w => ⟨fun hadj => ?_, ?_⟩⟩
  · apply hG.eq_penultimate_of_adj_end hp hadj
    by_contra hw
    have := hmax _ _ _ (hp.concat hw hadj)
    simp [Walk.length_concat] at this
  · rintro rfl
    exact (p.adj_penultimate hnil).symm

/-- Deleting the edges at the neighbor `u` of a leaf `v` lowers the vertex cover number by
one. -/
private lemma vertexCoverNum_eq_deleteIncidenceSet_add_one {u v : V}
    (hv : ∀ w, G.Adj v w ↔ w = u) :
    G.vertexCoverNum = (G.deleteIncidenceSet u).vertexCoverNum + 1 := by
  have huv : G.Adj u v := ((hv u).2 rfl).symm
  apply le_antisymm
  · obtain ⟨C, hCcard, hC⟩ := vertexCoverNum_exists (G.deleteIncidenceSet u)
    have hcov : G.IsVertexCover (insert u C) := by
      intro a b hab
      by_cases ha : a = u
      · simp [ha]
      by_cases hb : b = u
      · simp [hb]
      rcases hC (deleteIncidenceSet_adj.2 ⟨hab, ha, hb⟩) with h | h
      · exact Or.inl (Set.mem_insert_of_mem _ h)
      · exact Or.inr (Set.mem_insert_of_mem _ h)
    calc G.vertexCoverNum ≤ (insert u C).encard := hcov.vertexCoverNum_le
      _ ≤ C.encard + 1 := Set.encard_insert_le _ _
      _ = _ := by rw [hCcard]
  · obtain ⟨C, hCcard, hC⟩ := vertexCoverNum_exists G
    have hcov : (G.deleteIncidenceSet u).IsVertexCover (C \ {u, v}) := by
      intro a b hab
      obtain ⟨hab, ha, hb⟩ := deleteIncidenceSet_adj.1 hab
      have hav : a ≠ v := fun h => hb ((hv b).1 (h ▸ hab))
      have hbv : b ≠ v := fun h => ha ((hv a).1 (h ▸ hab.symm))
      rcases hC hab with h | h
      · exact Or.inl ⟨h, by simp [ha, hav]⟩
      · exact Or.inr ⟨h, by simp [hb, hbv]⟩
    have hle : (C \ {u, v}).encard + 1 ≤ C.encard := by
      rcases hC huv with h | h
      · calc (C \ {u, v}).encard + 1 ≤ (C \ {u}).encard + 1 := by
              gcongr
              exact Set.singleton_subset_iff.2 (Set.mem_insert _ _)
          _ = C.encard := Set.encard_sdiff_singleton_add_one h
      · calc (C \ {u, v}).encard + 1 ≤ (C \ {v}).encard + 1 := by
              gcongr
              exact Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          _ = C.encard := Set.encard_sdiff_singleton_add_one h
    calc (G.deleteIncidenceSet u).vertexCoverNum + 1 ≤ (C \ {u, v}).encard + 1 := by
          gcongr
          exact hcov.vertexCoverNum_le
      _ ≤ C.encard := hle
      _ = _ := hCcard

variable [Fintype V] {K : Type*} [Field K]

/-- Deleting the edges at the neighbor `u` of a leaf `v` lowers the rank of the adjacency
matrix by two, over any field. -/
private lemma rank_adjMatrix_eq_deleteIncidenceSet_add_two [DecidableRel G.Adj] {u v : V}
    (hv : ∀ w, G.Adj v w ↔ w = u) [DecidableRel (G.deleteIncidenceSet u).Adj] :
    (G.adjMatrix K).rank = ((G.deleteIncidenceSet u).adjMatrix K).rank + 2 := by
  classical
  have huv : G.Adj u v := ((hv u).2 rfl).symm
  have hne : u ≠ v := huv.ne
  set A := G.adjMatrix K with hA
  set A' := (G.deleteIncidenceSet u).adjMatrix K with hA'
  set W := Submodule.span K (Set.range A'.col)
  set e : V → K := Pi.single u 1 with he
  set b : V → K := A.col u with hb
  have hcolv : A.col v = e := by
    ext x
    by_cases hx : x = u
    · simp [hA, he, Matrix.col, adjMatrix_apply, hx, huv]
    · have : ¬G.Adj x v := fun h => hx ((hv x).1 h.symm)
      simp [hA, he, Matrix.col, adjMatrix_apply, hx, this]
  have hcol' : ∀ w, w ≠ u → w ≠ v →
      A.col w = A'.col w + (if G.Adj u w then (1 : K) else 0) • e := by
    intro w hwu hwv
    ext x
    by_cases hx : x = u
    · subst hx
      by_cases h : G.Adj x w <;>
        simp [hA, hA', he, Matrix.col, adjMatrix_apply, deleteIncidenceSet_adj, h]
    · by_cases h : G.Adj u w <;>
        simp [hA, hA', he, Matrix.col, adjMatrix_apply, deleteIncidenceSet_adj, hx, hwu, adj_comm,
          h]
  have hzero : ∀ w, w = u ∨ w = v → A'.col w = 0 := by
    rintro w (rfl | rfl)
    · ext x
      simp [hA', Matrix.col, adjMatrix_apply, deleteIncidenceSet_adj]
    · ext x
      have : ¬((G.deleteIncidenceSet u).Adj x w) := by
        rw [deleteIncidenceSet_adj]
        rintro ⟨h, hxu, -⟩
        exact hxu ((hv x).1 h.symm)
      simp [hA', Matrix.col, adjMatrix_apply, this]
  have hspan : Submodule.span K (Set.range A.col) = W ⊔ Submodule.span K {e, b} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      by_cases hwu : w = u
      · rw [hwu]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      by_cases hwv : w = v
      · rw [hwv, hcolv]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
      rw [hcol' w hwu hwv]
      refine Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self w)) ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e {b}))
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        by_cases hw : w = u ∨ w = v
        · rw [hzero w hw]
          exact zero_mem _
        push Not at hw
        have : A'.col w = A.col w - (if G.Adj u w then (1 : K) else 0) • A.col v := by
          rw [hcol' w hw.1 hw.2, hcolv]
          abel
        rw [this]
        refine sub_mem (Submodule.subset_span (Set.mem_range_self w)) ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self v))
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · rw [← hcolv]
          exact Submodule.subset_span (Set.mem_range_self v)
        · exact Submodule.subset_span (Set.mem_range_self u)
  have hW : ∀ z ∈ W, z u = 0 ∧ z v = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      refine ⟨by simp [hA', Matrix.col, adjMatrix_apply, deleteIncidenceSet_adj], ?_⟩
      have : ¬((G.deleteIncidenceSet u).Adj v w) := by
        rw [deleteIncidenceSet_adj]
        rintro ⟨h, -, hwu⟩
        exact hwu ((hv w).1 h)
      simp [hA', Matrix.col, adjMatrix_apply, this]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have hbu : b u = 0 := by simp [hb, hA, Matrix.col, adjMatrix_apply]
  have hbv : b v = 1 := by simp [hb, hA, Matrix.col, adjMatrix_apply, huv]
  have heu : e u = 1 := by simp [he]
  have hev : e v = 0 := by simp [he, hne.symm]
  have hdisj : W ⊓ Submodule.span K {e, b} = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzW, hz⟩
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hz
    obtain ⟨h1, h2⟩ := hW _ hzW
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbu, hbv, heu, hev] at h1 h2
    simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
    simp [h1, h2]
  have hpair : Module.finrank K (Submodule.span K {e, b}) = 2 := by
    have hli : LinearIndependent K ![e, b] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 := congrFun hst u
      have h2 := congrFun hst v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbu, hbv, heu, hev, Pi.zero_apply]
        at h1 h2
      simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
      exact ⟨h1, h2⟩
    have hrange : Set.range ![e, b] = {e, b} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have := finrank_span_eq_card hli
    rwa [hrange, Fintype.card_fin] at this
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hspan]
  have := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {e, b})
  rw [hdisj, finrank_bot, hpair] at this
  omega

/-- **Rank of the adjacency matrix of a forest.** For every finite acyclic simple graph $G$ and
every field $K$, the rank over $K$ of the adjacency matrix of $G$ is twice the vertex cover number
$\beta(G)$, the least number of vertices meeting every edge:
$\operatorname{rank}_K \operatorname{Adj}(G) = 2\beta(G)$.

Background, not part of this statement and not proved here: over the real numbers, Cvetković
and Gutman (*Mat. Vesnik* 9 (1972) 141–150) proved that a tree on $n$ vertices whose maximum
matchings have $\nu$ edges has nullity $n - 2\nu$, that is, rank $2\nu$ (Gutman and Borovićanin,
*Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*,
Zb. Rad. (Beogr.) 14(22) (2011) 137–154, Theorem 1); in a bipartite graph $\nu = \beta(G)$ by
Kőnig's theorem. -/
theorem IsAcyclic.rank_adjMatrix [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ((G.adjMatrix K).rank : ℕ∞) = 2 * G.vertexCoverNum := by
  classical
  induction hn : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hbot : G = ⊥
  · subst hbot
    have : (⊥ : SimpleGraph V).adjMatrix K = 0 := by
      ext x y
      simp [adjMatrix_apply]
    simp [this]
  obtain ⟨u, v, hv⟩ := hG.exists_leaf hbot
  have huv : G.Adj u v := ((hv u).2 rfl).symm
  have hlt : (G.deleteIncidenceSet u).edgeSet.ncard < n := by
    rw [← hn]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [edgeSet_deleteIncidenceSet]
    refine Set.sdiff_ssubset_left_iff.2 ⟨s(u, v), ?_, ?_⟩
    · exact huv
    · exact ⟨huv, by simp⟩
  have ih' := ih _ hlt (hG.anti (deleteIncidenceSet_le G u)) rfl
  rw [rank_adjMatrix_eq_deleteIncidenceSet_add_two hv,
    vertexCoverNum_eq_deleteIncidenceSet_add_one hv]
  push_cast
  rw [ih']
  ring

end SimpleGraph
