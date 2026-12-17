/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.Sublists
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Upper bounds for small Ramsey numbers

A triangle-free graph whose complement is triangle-free has fewer than six vertices, and a
triangle-free graph whose complement has no clique of size four has fewer than nine. Both bounds
come from the degree bound in a triangle-free graph without large independent sets and from the
graph induced on the non-neighbors of a vertex. The file also reduces the absence of `k`-cliques
in a graph on `Fin n` to a check of the length-`k` sublists of the vertices, which the kernel can
decide.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyBounds

open _root_.SimpleGraph

section TriangleFree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- In a triangle-free graph whose complement has no clique of size `k`, every vertex has fewer
than `k` neighbors, since all neighbors of a vertex in a triangle-free graph are independent. -/
theorem degree_lt_of_no_indepSet [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  by_contra! h
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) h
  apply hI s
  refine ⟨(G.isClique_compl).mpr ((G.isIndepSet_neighborSet_of_triangleFree hG v).mono ?_), hcard⟩
  simpa only [← G.coe_neighborFinset v] using Finset.coe_subset.mpr hs

omit [Fintype V] in
/-- If `G` is triangle-free and its complement has no clique of size `k + 1`, then the graph
induced on the non-neighbors of a vertex `v` is triangle-free and its complement has no clique of
size `k`: an independent `k`-set among the non-neighbors would extend by `v` to one of size
`k + 1`. -/
theorem cliqueFree_induce_nonneighbors {v : V} (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree (k + 1)) :
    let H := G.induce (Gᶜ.neighborSet v)
    H.CliqueFree 3 ∧ Hᶜ.CliqueFree k := by
  classical
  let S := Gᶜ.neighborSet v
  have he : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext a b
    simp [compl_adj, Subtype.ext_iff]
  refine ⟨(G.cliqueFree_induce_iff S 3).2 hG.cliqueFreeOn, ?_⟩
  change (G.induce S)ᶜ.CliqueFree k
  rw [he, cliqueFree_induce_iff]
  exact fun _ hs hc => hI _ (hc.insert fun b hb => hs hb)

/-- A triangle-free graph whose complement is triangle-free has fewer than six vertices. -/
theorem card_lt_six (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree 3) :
    Fintype.card V < 6 := by
  classical
  by_contra! h
  have ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hd := degree_lt_of_no_indepSet hG hI v
  have hc := degree_lt_of_no_indepSet hI (by simpa only [compl_compl] using hG) v
  rw [degree_compl] at hc
  omega

/-- A triangle-free graph whose complement has no clique of size four has fewer than nine
vertices. -/
theorem card_lt_nine (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree 4) :
    Fintype.card V < 9 := by
  classical
  by_contra! h
  -- Each vertex has at most three neighbors and at most five non-neighbors.
  have bounds (v : V) : G.degree v = 3 ∧ Fintype.card V = 9 := by
    have hd := degree_lt_of_no_indepSet hG hI v
    obtain ⟨ht, hi⟩ := cliqueFree_induce_nonneighbors (v := v) hG hI
    have hc := card_lt_six ht hi
    rw [card_neighborSet_eq_degree, degree_compl] at hc
    omega
  have ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  -- A cubic graph on nine vertices would have odd degree sum.
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [fun w => (bounds w).1, Finset.sum_const, Finset.card_univ, (bounds v).2,
    smul_eq_mul] at hsum
  omega

end TriangleFree

/-- A graph on `Fin n` has no clique of size `k` if no length-`k` sublist of `List.finRange n` is
pairwise adjacent, a condition the kernel can decide. The length-`k` sublists of the vertex list
contain an ordering of every `k`-set. -/
theorem cliqueFree_of_sublists {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ((List.finRange n).sublistsLen k).all (fun l => !decide (l.Pairwise G.Adj)) = true) :
    G.CliqueFree k := by
  intro s hs
  let l := (List.finRange n).filter (· ∈ s)
  have hmem (v : Fin n) : v ∈ l ↔ v ∈ s := by simp [l]
  have he : l.toFinset = s := by ext v; simp [hmem]
  have hd : l.Nodup := (List.nodup_finRange n).filter _
  have hl : l ∈ (List.finRange n).sublistsLen k := by
    refine List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩
    rw [← List.toFinset_card_of_nodup hd, he, hs.card_eq]
  have hc : l.Pairwise G.Adj := hd.imp_of_mem fun ha hb =>
    hs.isClique ((hmem _).mp ha) ((hmem _).mp hb)
  simpa [hc] using List.all_eq_true.mp h l hl

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyBounds
