/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.IsLinearForest

/-!
# Linear arboricity of forests

A color class is a spanning graph with no cycles and degree at most two. A color may be
unused. On a forest the degree lower bound is sharp: restore a leaf edge in any class
with a free slot at its attachment vertex. No previously colored edge needs to change class.
-/

@[expose] public section

namespace SimpleGraph

open MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition (IsLinearForest)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- **Partition of the edges into `k` linear forests.** Each indexed class is a spanning
subgraph satisfying the existing linear-forest predicate. Every graph edge occurs in
exactly one class, and a class can be empty.

Source: Chen, Hao and Yu, [§1, p. 1](https://arxiv.org/pdf/2207.07169v1#page=1), for linear
forest partitions and the definition of linear arboricity. -/
structure IsLinearForestPartition (G : SimpleGraph V) (F : Fin k → SimpleGraph V) : Prop where
  /-- Each color class is a linear forest. -/
  linear : ∀ i, IsLinearForest (F i)
  /-- No class uses an edge outside the graph. -/
  sub : ∀ i, F i ≤ G
  /-- Each edge has a unique class. -/
  uniqueClass : ∀ {u v}, G.Adj u v → ∃! i, (F i).Adj u v

private theorem degree_sum {F : Fin k → SimpleGraph V} (h : G.IsLinearForestPartition F)
    [DecidableRel G.Adj] [∀ i, DecidableRel (F i).Adj] (v : V) :
    G.degree v = ∑ i, (F i).degree v := by
  classical
  have eq : G.neighborFinset v = Finset.univ.biUnion (fun i => (F i).neighborFinset v) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun hw => (h.uniqueClass hw).exists, fun ⟨i,hi⟩ => h.sub i hi⟩
  rw [← card_neighborFinset_eq_degree, eq, Finset.card_biUnion]
  · simp [card_neighborFinset_eq_degree]
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro w wi wj
    have a := ((F i).mem_neighborFinset v w).mp wi
    have b := ((F j).mem_neighborFinset v w).mp wj
    exact ne ((h.uniqueClass (h.sub i a)).unique a b)

/-- **Degree lower bound for a linear-forest partition.** In any finite graph, not
necessarily a forest, every vertex has degree at most twice the number of classes.

Source: Chen, Hao and Yu, [§1, p. 1](https://arxiv.org/pdf/2207.07169v1#page=1). -/
theorem IsLinearForestPartition.degree_le {F : Fin k → SimpleGraph V}
    (h : G.IsLinearForestPartition F) [DecidableRel G.Adj] (v : V) : G.degree v ≤ 2 * k := by
  classical
  rw [degree_sum h]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h.linear i).2 v)).trans_eq
    (by simp [Nat.mul_comm])

private theorem singleton_degree_bound [DecidableEq V] (x y v : V) : (edge x y).degree v ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha := (mem_neighborFinset _ _ _).mp ha
  have hb := (mem_neighborFinset _ _ _).mp hb
  rw [edge_adj] at ha hb; grind

-- A nonempty forest has a genuine leaf, even if some other components are isolated.
private theorem exists_leaf [DecidableRel G.Adj] (acyc : G.IsAcyclic) (non : G.edgeSet.Nonempty) :
    ∃ x y, G.Adj x y ∧ G.degree x = 1 := by
  classical
  obtain ⟨⟨u,v⟩, (uv : G.Adj u v)⟩ := non
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hv : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    (ConnectedComponent.sound uv.reachable).symm
  let _ : Nontrivial C.supp := ⟨⟨⟨u,hu⟩, ⟨v,hv⟩, fun eq => uv.ne (congrArg Subtype.val eq)⟩⟩
  have tree : (G.induce C.supp).IsTree := ⟨C.connected_toSimpleGraph, acyc.induce _⟩
  obtain ⟨a, leaf⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨b, ab, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  refine ⟨a.val, b.val, ab, degree_eq_one_iff_existsUnique_adj.mpr ⟨b.val, ab, ?_⟩⟩
  intro w aw
  have hw : w ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    ((ConnectedComponent.sound aw.symm.reachable).trans
      ((ConnectedComponent.mem_supp_iff _ _).mp a.property))
  exact congrArg Subtype.val (uniq ⟨w,hw⟩ aw)

/-- **Restore a leaf edge without recoloring.** Suppose the degree bound `2k` holds in
a finite forest. Every partition of the graph with one leaf edge removed extends to a
partition of the whole forest. Each old class is contained in its new class, so the
unique class of every previously colored edge stays fixed.

Source: Chen, Hao and Yu, [§3, p. 5](https://arxiv.org/pdf/2207.07169v1#page=5), for the
forest bound; the extension statement for an arbitrary partition is proved here. -/
theorem IsAcyclic.extend_linearForestPartition [DecidableRel G.Adj] (acyc : G.IsAcyclic)
    (bound : ∀ v, G.degree v ≤ 2 * k) {x y : V} (xy : G.Adj x y) (leaf : G.degree x = 1)
    {F : Fin k → SimpleGraph V} (part : (G \ edge x y).IsLinearForestPartition F) :
    ∃ H : Fin k → SimpleGraph V, G.IsLinearForestPartition H ∧ ∀ i, F i ≤ H i := by
  classical
  let E := edge x y
  let K := G \ E
  have eG : E ≤ G := (edge_le_iff G).mpr (.inr xy)
  have subG : K ≤ G := sdiff_le
  have lost : K.degree y < G.degree y := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro w hw; exact (G.mem_neighborFinset _ _).mpr (subG ((K.mem_neighborFinset _ _).mp hw))
    · intro eq
      have yes := (G.mem_neighborFinset _ _).mpr xy.symm
      rw [← eq] at yes
      have no := ((K.mem_neighborFinset _ _).mp yes).2
      exact no ((edge_adj ..).mpr ⟨Or.inr ⟨rfl,rfl⟩, xy.ne.symm⟩)
  have slot : ∃ i, (F i).degree y < 2 := by
    by_contra! full
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => full i)
    have sum := degree_sum part y
    change K.degree y = _ at sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lower
    have := bound y; omega
  obtain ⟨j,hj⟩ := slot
  let H (i : Fin k) := if i = j then F i ⊔ E else F i
  have hsub (i) : H i ≤ G := by
    dsimp [H]; split
    · exact sup_le ((part.sub i).trans subG) eG
    · exact (part.sub i).trans subG
  have old (i) : F i ≤ H i := by dsimp [H]; split <;> first | exact le_sup_left | exact le_rfl
  have mem (i) (a b : V) : (H i).Adj a b ↔ (F i).Adj a b ∨ (i = j ∧ E.Adj a b) := by
    by_cases eq : i = j <;> simp [H, eq]
  refine ⟨H, ⟨?_, hsub, ?_⟩, old⟩
  · intro i; refine ⟨acyc.anti (hsub i), ?_⟩
    intro v
    by_cases ij : i = j
    · subst i; by_cases vx : v = x
      · subst v; exact ((H j).degree_le_of_le (v := x) (hsub j)).trans (by omega)
      by_cases vy : v = y
      · subst v
        have upper : (H j).degree y ≤ (F j).degree y + E.degree y := by
          have incl : H j ≤ F j ⊔ E := by simp [H]
          apply (degree_le_of_le (v := y) incl).trans
          rw [← card_neighborFinset_eq_degree, neighborFinset_sup]; exact Finset.card_union_le _ _
        have one := singleton_degree_bound x y y; change E.degree y ≤ 1 at one; omega
      · have eq : (H j).neighborFinset v = (F j).neighborFinset v := by
          ext w; simp only [mem_neighborFinset, mem, true_and]
          have no : ¬ E.Adj v w := by rw [edge_adj]; tauto
          simp [no]
        rw [← card_neighborFinset_eq_degree, eq, card_neighborFinset_eq_degree]
        exact (part.linear j).2 v
    · have incl : H i ≤ F i := by simp [H, ij]
      exact (degree_le_of_le (v := v) incl).trans ((part.linear i).2 v)
  · intro a b hab
    by_cases special : E.Adj a b
    · refine ⟨j, (mem j a b).mpr (.inr ⟨rfl,special⟩), ?_⟩
      intro i hi
      rcases (mem i a b).mp hi with prev | ⟨eq,_⟩
      · exact ((part.sub i prev).2 special).elim
      · exact eq
    · obtain ⟨i, hi, uni⟩ := part.uniqueClass (show K.Adj a b from ⟨hab, special⟩)
      refine ⟨i, old i hi, fun z hz => uni z ?_⟩
      simpa [mem, special] using hz

private theorem build_partition {G : SimpleGraph V} [DecidableRel G.Adj] (acyc : G.IsAcyclic)
    (bound : ∀ v, G.degree v ≤ 2 * k) :
    ∃ F : Fin k → SimpleGraph V, G.IsLinearForestPartition F := by
  classical
  by_cases non : G.edgeSet.Nonempty
  · obtain ⟨x,y,xy,leaf⟩ := exists_leaf acyc non
    let K := G \ edge x y
    have sub : K ≤ G := sdiff_le
    have less : K.edgeSet.ncard < G.edgeSet.ncard := by
      refine Set.ncard_lt_ncard ?_ G.edgeSet.toFinite
      refine ⟨edgeSet_mono sub, ?_⟩
      intro rev
      have ko : K.Adj x y := rev (show s(x,y) ∈ G.edgeSet from xy)
      exact ko.2 ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩, xy.ne⟩)
    obtain ⟨F,hF⟩ := build_partition (G := K) (acyc.anti sub)
      (fun v => (degree_le_of_le sub).trans (bound v))
    obtain ⟨H,hH,_⟩ := acyc.extend_linearForestPartition bound xy leaf hF
    exact ⟨H,hH⟩
  · have bot := edgeSet_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp non)
    subst G
    exact ⟨fun _ => ⊥, ⟨fun _ => ⟨isAcyclic_bot, by simp⟩, fun _ => le_rfl,
      fun {_ _} impossible => impossible.elim⟩⟩
termination_by G.edgeSet.ncard
decreasing_by exact less

/-- **Linear-forest partition threshold for a finite forest.** A partition into `k`
possibly empty linear forests exists exactly when the maximum degree is at most `2k`.
The graph may be disconnected, and `k = 0` is permitted.

Source: Chen, Hao and Yu, [§3, first paragraph, p. 5](https://arxiv.org/pdf/2207.07169v1#page=5),
for the forest case, with the general degree lower bound in §1, p. 1. -/
theorem IsAcyclic.linearForestPartition_iff [DecidableRel G.Adj] (acyc : G.IsAcyclic) (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V, G.IsLinearForestPartition F) ↔ G.maxDegree ≤ 2 * k := by
  constructor
  · rintro ⟨F,hF⟩; exact G.maxDegree_le_of_forall_degree_le _ hF.degree_le
  · intro h; exact build_partition acyc fun v => (G.degree_le_maxDegree v).trans h

/-- **Linear arboricity of a forest.** For maximum degree `Δ`, the least size of a
linear-forest partition is `⌈Δ/2⌉`, expressed as `(Δ+1)/2` in natural-number arithmetic.
This is an attained minimum and is zero for an edgeless graph.

Source: Chen, Hao and Yu, [§3, p. 5](https://arxiv.org/pdf/2207.07169v1#page=5), explicitly
state the forest formula; the zero-class case follows from the empty-edge convention. -/
theorem IsAcyclic.isLeast_linearArboricity [DecidableRel G.Adj] (acyc : G.IsAcyclic) :
    IsLeast {k : ℕ | ∃ F : Fin k → SimpleGraph V, G.IsLinearForestPartition F}
      ((G.maxDegree + 1) / 2) := by
  refine ⟨(acyc.linearForestPartition_iff _).mpr (by omega), ?_⟩
  intro k h; have := (acyc.linearForestPartition_iff k).mp h; omega

end SimpleGraph
