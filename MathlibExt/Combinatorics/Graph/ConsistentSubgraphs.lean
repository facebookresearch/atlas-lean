/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting consistent subgraphs

An edge points from a parent to a child. A vertex set is consistent (satisfies the *true-path
rule*) if and only if it contains every parent of each of its vertices. We count the induced
subgraphs specified by these sets. Deleting a vertex also deletes every edge incident to it.

## Reference

* Y. Peng, Y. Jiang and P. Radivojac, *Enumerating consistent sub-graphs of directed acyclic
  graphs: an insight into biomedical ontologies*, Bioinformatics 34(13) (2018), i313,
  §§3.3–5.2, <https://doi.org/10.1093/bioinformatics/bty268>.
-/

@[expose] public section

namespace Digraph

open Finset Relation

variable {V : Type*} (G : Digraph V)

/-- A vertex set is consistent if it contains every parent of each of its vertices. -/
def IsConsistent (S : Finset V) : Prop := ∀ v ∈ S, ∀ u, G.Adj u v → u ∈ S

/-- Closing under single edges is equivalent to closing under paths of arbitrary length. -/
theorem isConsistent_iff_reachable (S : Finset V) :
    IsConsistent G S ↔ ∀ v ∈ S, ∀ u, ReflTransGen G.Adj u v → u ∈ S := by
  constructor
  · intro h v hv u p
    exact p.head_induction_on hv fun e _ ih ↦ h _ ih _ e
  · intro h v hv u e
    exact h _ hv _ (.single e)

/-- The reversed graph has the same vertices and the opposite edge orientation. -/
def reverse : Digraph V := ⟨flip G.Adj⟩

instance [DecidableRel G.Adj] : DecidableRel G.reverse.Adj := fun x y ↦ ‹DecidableRel G.Adj› y x

/-- The members of the powerset of `B` consistent for the graph induced on `B`. -/
noncomputable def subgraphsOn (B : Finset V) : Finset (Finset V) := by
  classical
  exact B.powerset.filter fun S ↦ ∀ v ∈ S, ∀ u ∈ B, G.Adj u v → u ∈ S

/-- Membership in the induced family restricts the parent condition to the remaining vertices. -/
theorem mem_subgraphsOn {B S : Finset V} : S ∈ subgraphsOn G B ↔
    S ⊆ B ∧ ∀ v ∈ S, ∀ u ∈ B, G.Adj u v → u ∈ S := by
  classical
  simp [subgraphsOn]

/-- The number of consistent subgraphs of the graph induced on `B`. -/
noncomputable def cdagOn (B : Finset V) : ℕ := (subgraphsOn G B).card

/-- For decidable edges, filter the powerset of the retained vertices to compute an induced
count without deciding reachability. -/
theorem cdagOn_eq_filter [DecidableEq V] [DecidableRel G.Adj] (B : Finset V) : cdagOn G B =
    (B.powerset.filter fun S ↦ ∀ v ∈ S, ∀ u ∈ B, G.Adj u v → u ∈ S).card := by
  unfold cdagOn
  congr 1
  ext S
  simp [mem_subgraphsOn]

variable [Fintype V]

/-- All consistent induced subgraphs, represented by their vertex sets. -/
noncomputable def consistentSubgraphs : Finset (Finset V) := subgraphsOn G univ

variable {G} in
/-- A vertex set belongs to `consistentSubgraphs G` if and only if it is consistent in `G`. -/
@[simp] theorem mem_consistentSubgraphs {S : Finset V} :
    S ∈ consistentSubgraphs G ↔ IsConsistent G S := by
  simp [consistentSubgraphs, mem_subgraphsOn, IsConsistent]

/-- The count of consistent subgraphs, including the empty and full subgraphs. -/
noncomputable def cdag : ℕ := (consistentSubgraphs G).card

/-- The ancestors of a vertex, including the vertex itself. -/
noncomputable def extendedAncestors (u : V) : Finset V := by
  classical exact univ.filter fun v ↦ ReflTransGen G.Adj v u

/-- The descendants of a vertex, including the vertex itself. -/
noncomputable def extendedDescendants (u : V) : Finset V := by
  classical exact univ.filter fun v ↦ ReflTransGen G.Adj u v

/-- The children of a vertex are its parents in the reversed digraph. -/
def childrenOf [DecidableRel G.Adj] (v : V) : Finset V := G.reverse.parentsOf v

variable {G} in
/-- Membership in the children of a vertex is forward adjacency. -/
@[simp] theorem mem_childrenOf [DecidableRel G.Adj] {v w : V} : w ∈ G.childrenOf v ↔ G.Adj v w :=
  mem_parentsOf

variable {G} in
/-- Membership in the extended ancestors means reachability to the pivot. -/
@[simp] theorem mem_extendedAncestors {u x : V} :
    x ∈ extendedAncestors G u ↔ ReflTransGen G.Adj x u := by classical simp [extendedAncestors]

variable {G} in
/-- Membership in the extended descendants means reachability from the pivot. -/
@[simp] theorem mem_extendedDescendants {u x : V} :
    x ∈ extendedDescendants G u ↔ ReflTransGen G.Adj u x := by classical simp [extendedDescendants]

/-- A vertex set is consistent in `G` if and only if its complement is consistent in the
reversed digraph. -/
theorem isConsistent_iff_reverse_compl [DecidableEq V] (S : Finset V) :
    IsConsistent G S ↔ IsConsistent (reverse G) Sᶜ := by
  simp only [IsConsistent, reverse, mem_compl]
  constructor
  · intro h v hv u e hu
    exact hv (h _ hu _ e)
  · intro h v hv u e
    by_contra hu
    exact h _ hu _ e hv

/-- Reversing all edges preserves the count of consistent subgraphs. -/
theorem cdag_reverse : cdag G = cdag (reverse G) := by
  classical
  apply card_nbij' (·ᶜ) (·ᶜ)
  · intro S h
    exact mem_consistentSubgraphs.mpr ((isConsistent_iff_reverse_compl G S).mp
      (mem_consistentSubgraphs.mp h))
  · intro S h
    exact mem_consistentSubgraphs.mpr ((isConsistent_iff_reverse_compl (reverse G) S).mp
      (mem_consistentSubgraphs.mp h))
  · exact fun S _ ↦ compl_compl S
  · exact fun S _ ↦ compl_compl S

section Pivot

variable [DecidableEq V]

/-- Omitting the pivot is equivalent to deleting all its descendants (Lemma 4.1). -/
theorem card_omitting (u : V) :
    ((consistentSubgraphs G).filter (u ∉ ·)).card = cdagOn G (extendedDescendants G u)ᶜ := by
  unfold cdagOn
  congr 1
  ext S
  simp only [mem_filter, mem_consistentSubgraphs, mem_subgraphsOn, mem_compl,
    mem_extendedDescendants]
  constructor
  · rintro ⟨h, hu⟩
    exact ⟨fun v hv ↦ mem_compl.mpr fun p ↦ hu
      ((isConsistent_iff_reachable G S).mp h v hv u (mem_extendedDescendants.mp p)),
      fun v hv x _ e ↦ h v hv x e⟩
  · rintro ⟨hB, h⟩
    have hn (v) (hv : v ∈ S) : ¬ ReflTransGen G.Adj u v := fun p ↦
      mem_compl.mp (hB hv) (mem_extendedDescendants.mpr p)
    exact ⟨fun v hv x e ↦ h v hv x (fun p ↦ hn v hv (p.tail e)) e,
      fun hu ↦ hn u hu .refl⟩

/-- A consistent set containing `u` contains all of `extendedAncestors G u`. Removing these
vertices gives a bijection with the consistent sets of the digraph induced on their complement
(Lemma 4.2). -/
theorem card_containing (u : V) :
    ((consistentSubgraphs G).filter (u ∈ ·)).card = cdagOn G (extendedAncestors G u)ᶜ := by
  classical
  let A := extendedAncestors G u
  have hu : u ∈ A := mem_extendedAncestors.mpr .refl
  have hA : IsConsistent G A := fun _ hv _ e ↦
    mem_extendedAncestors.mpr ((mem_extendedAncestors.mp hv).head e)
  have forced {S : Finset V} (h : IsConsistent G S) (hs : u ∈ S) : A ⊆ S :=
    fun _ hx ↦ (isConsistent_iff_reachable G S).mp h _ hs _ (mem_extendedAncestors.mp hx)
  apply card_nbij' (· \ A) (· ∪ A)
  · intro S hs
    obtain ⟨h, _⟩ := mem_filter.mp hs
    refine (mem_subgraphsOn G).mpr ⟨fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
    intro v hv x hx e
    exact mem_sdiff.mpr ⟨(mem_consistentSubgraphs.mp h) _ (mem_sdiff.mp hv).1 _ e,
      mem_compl.mp hx⟩
  · intro T ht
    obtain ⟨_, h⟩ := (mem_subgraphsOn G).mp ht
    refine mem_filter.mpr ⟨mem_consistentSubgraphs.mpr ?_, mem_union_right _ hu⟩
    intro v hv x e
    rcases mem_union.mp hv with hv | hv
    · by_cases hx : x ∈ A
      · exact mem_union_right _ hx
      · exact mem_union_left _ (h v hv x (mem_compl.mpr hx) e)
    · exact mem_union_right _ (hA _ hv _ e)
  · intro S hs
    obtain ⟨h, hs⟩ := mem_filter.mp hs
    exact sdiff_union_of_subset (forced (mem_consistentSubgraphs.mp h) hs)
  · intro T ht
    have sub := ((mem_subgraphsOn G).mp ht).1
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun hx ↦ ⟨Or.inl hx, mem_compl.mp (sub hx)⟩⟩

/-- Splitting on the pivot yields the sum of the two induced counts (Equation 1). -/
theorem cdag_pivot (u : V) :
    cdag G = cdagOn G (extendedDescendants G u)ᶜ + cdagOn G (extendedAncestors G u)ᶜ := by
  rw [← card_omitting, ← card_containing, add_comm]
  exact (card_filter_add_card_filter_not _).symm

/-- Removing the pivot and its descendants always removes at least one vertex. -/
theorem card_delete_descendants_le (u : V) :
    (extendedDescendants G u)ᶜ.card ≤ Fintype.card V - 1 := by
  rw [card_compl]
  have := card_pos.mpr ⟨u, mem_extendedDescendants.mpr (.refl : ReflTransGen G.Adj u u)⟩
  omega

/-- Two distinct parents of a loopless pivot force a drop of at least three vertices. -/
theorem card_delete_ancestors_le {u p q : V} (hloop : ¬ G.Adj u u) (hp : G.Adj p u) (hq : G.Adj q u)
    (hne : p ≠ q) : (extendedAncestors G u)ᶜ.card ≤ Fintype.card V - 3 := by
  have hpu : p ≠ u := fun h ↦ hloop (h ▸ hp)
  have hqu : q ≠ u := fun h ↦ hloop (h ▸ hq)
  have sub : {p, q, u} ⊆ extendedAncestors G u := by
    simp [insert_subset_iff, ReflTransGen.single hp, ReflTransGen.single hq, ReflTransGen.refl]
  have hcard := card_le_card sub
  simp [hne, hpu, hqu] at hcard
  rw [card_compl]
  omega

/-- In a finite acyclic digraph on `n = Fintype.card V` vertices, let `u` have at least two
parents. Deleting its extended descendants leaves at most `n - 1` vertices; deleting its
extended ancestors leaves at most `n - 3`. -/
theorem pivot_size_drop [DecidableRel G.Adj] (hw : G.IsAcyclic) (u : V)
    (hm : 2 ≤ (G.parentsOf u).card) :
    (extendedDescendants G u)ᶜ.card ≤ Fintype.card V - 1 ∧
    (extendedAncestors G u)ᶜ.card ≤ Fintype.card V - 3 := by
  classical
  obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.mp hm
  exact ⟨card_delete_descendants_le G u, card_delete_ancestors_le G (hw.irrefl u)
    (mem_parentsOf.mp hp) (mem_parentsOf.mp hq) ne⟩

end Pivot

/-- There are at least `2 ^ G.roots.card` consistent subgraphs: every subset of roots is
consistent, even when the digraph has cycles. -/
theorem two_pow_card_roots_le [DecidableRel G.Adj] : 2 ^ G.roots.card ≤ cdag G := by
  classical
  rw [← card_powerset]
  apply card_le_card
  intro S hS
  refine mem_consistentSubgraphs.mpr fun v hv u e ↦ False.elim ?_
  have h := mem_powerset.mp hS hv
  exact mem_roots.mp h u e

/-- By reversal, the number of leaves gives a second exponential lower bound. -/
theorem two_pow_card_leaves_le [DecidableRel G.Adj] : 2 ^ G.leaves.card ≤ cdag G := by
  rw [cdag_reverse G]
  exact two_pow_card_roots_le (reverse G)

/-- The count is at most the size of the full powerset. -/
theorem cdag_le_two_pow_card : cdag G ≤ 2 ^ Fintype.card V := by
  classical
  rw [← card_univ, ← card_powerset]
  exact card_le_card fun S _ ↦ mem_powerset.mpr (subset_univ S)

/-- The edgeless digraph on `V` has `cdag (⊥ : Digraph V) = 2 ^ Fintype.card V`: every vertex
subset is consistent. -/
theorem cdag_discrete : cdag (⊥ : Digraph V) = 2 ^ Fintype.card V := by
  classical
  simp [cdag, consistentSubgraphs, subgraphsOn]

/-- On a finite decidable relation, the count can be checked by exhaustive enumeration. -/
theorem cdag_eq_filter [DecidableEq V] [DecidableRel G.Adj] : cdag G =
    (univ.powerset.filter fun S : Finset V ↦ ∀ v ∈ S, ∀ u, G.Adj u v → u ∈ S).card := by
  unfold cdag
  congr 1
  ext S
  simp [IsConsistent]

/-- Edges of the directed chain join consecutive indices without wrapping at the end. -/
def chain (n : ℕ) : Digraph (Fin n) := ⟨fun i j ↦ i.val + 1 = j.val⟩

private theorem chain_reach {n : ℕ} {i j : Fin n} (h : i.val ≤ j.val) :
    ReflTransGen (chain n).Adj i j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  induction k generalizing j with
  | zero => exact (Fin.ext (by omega) : i = j) ▸ ReflTransGen.refl
  | succ k ih =>
    let t : Fin n := ⟨i.val + k, by omega⟩
    exact (ih (j := t) (by dsimp [t]; omega) rfl).tail (by dsimp [chain, t]; omega)

/-- The directed chain on `n` vertices has `cdag (chain n) = n + 1` consistent subgraphs, one
for each initial segment, including the empty segment. -/
theorem cdag_chain (n : ℕ) : cdag (chain n) = n + 1 := by
  classical
  let seg (k : ℕ) := univ.filter fun i : Fin n ↦ i.val < k
  let cut (S : Finset (Fin n)) := S.sup fun i ↦ i.val + 1
  have mem_seg {k} {i : Fin n} : i ∈ seg k ↔ i.val < k := by simp [seg]
  have seg_cut {S} (h : IsConsistent (chain n) S) : seg (cut S) = S := by
    ext i
    rw [mem_seg]
    constructor
    · intro hi
      obtain ⟨j, hj, hij⟩ := Finset.lt_sup_iff.mp hi
      exact (isConsistent_iff_reachable _ _).mp h _ hj _ (chain_reach (by omega))
    · exact fun hi ↦ Nat.lt_of_succ_le (le_sup (f := fun j : Fin n ↦ j.val + 1) hi)
  rw [← card_range (n + 1)]
  apply card_nbij' cut seg
  · intro S _
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.sup_le fun i _ ↦ i.isLt))
  · intro k _
    exact mem_consistentSubgraphs.mpr fun j hj i e ↦
      mem_seg.mpr (by have := mem_seg.mp hj; change i.val + 1 = j.val at e; omega)
  · exact fun S h ↦ seg_cut (mem_consistentSubgraphs.mp h)
  · intro k hk
    have hkn := mem_range.mp hk
    apply Nat.le_antisymm (Finset.sup_le fun _ hi ↦ mem_seg.mp hi)
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      let i : Fin n := ⟨k, by omega⟩
      exact le_sup (f := fun j : Fin n ↦ j.val + 1) (mem_seg.mpr (Nat.lt_succ_self i.val))

/-- Both the empty vertex set and the full vertex set are consistent in `G`. -/
theorem empty_univ_consistent : IsConsistent G ∅ ∧ IsConsistent G univ := by
  simp [IsConsistent]

section Components

omit [Fintype V]

private theorem restrict_mem {B C S : Finset V} [DecidableEq V] (h : S ∈ subgraphsOn G B)
    (sub : C ⊆ B) : S ∩ C ∈ subgraphsOn G C := by
  refine (mem_subgraphsOn G).mpr ⟨inter_subset_right, ?_⟩
  intro v hv u hu e
  exact mem_inter.mpr ⟨((mem_subgraphsOn G).mp h).2 _ (mem_inter.mp hv).1 _ (sub hu) e, hu⟩

/-- Disjoint induced subgraphs with no edges between them contribute independent factors. -/
theorem cdagOn_union [DecidableEq V] (B C : Finset V) (hd : Disjoint B C)
    (sep : ∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c ∧ ¬ G.Adj c b) :
    cdagOn G (B ∪ C) = cdagOn G B * cdagOn G C := by
  unfold cdagOn
  rw [← card_product]
  apply card_nbij' (fun S ↦ (S ∩ B, S ∩ C)) (fun p ↦ p.1 ∪ p.2)
  · intro S h
    exact mem_product.mpr ⟨restrict_mem G h subset_union_left,
      restrict_mem G h subset_union_right⟩
  · rintro ⟨S, T⟩ h
    obtain ⟨hs, ht⟩ := mem_product.mp h
    obtain ⟨sb, hs⟩ := (mem_subgraphsOn G).mp hs
    obtain ⟨tc, ht⟩ := (mem_subgraphsOn G).mp ht
    refine (mem_subgraphsOn G).mpr ⟨union_subset_union sb tc, ?_⟩
    intro v hv u hu e
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hu with hu | hu
    · exact mem_union_left _ (hs _ hv _ hu e)
    · exact ((sep _ (sb hv) _ hu).2 e).elim
    · exact ((sep _ hu _ (tc hv)).1 e).elim
    · exact mem_union_right _ (ht _ hv _ hu e)
  · intro S h
    exact (inter_union_distrib_left S B C).symm.trans
      (inter_eq_left.mpr ((mem_subgraphsOn G).mp h).1)
  · rintro ⟨S, T⟩ h
    obtain ⟨hs, ht⟩ := mem_product.mp h
    have sb := ((mem_subgraphsOn G).mp hs).1
    have tc := ((mem_subgraphsOn G).mp ht).1
    apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union]
    · exact ⟨fun ⟨h, hb⟩ ↦ h.resolve_right (fun ht ↦ disjoint_left.mp hd hb (tc ht)),
        fun hs ↦ ⟨Or.inl hs, sb hs⟩⟩
    · exact ⟨fun ⟨h, hc⟩ ↦ h.resolve_left (fun hs ↦ disjoint_left.mp hd (sb hs) hc),
        fun ht ↦ ⟨Or.inr ht, tc ht⟩⟩

/-- With no vertices, the only consistent subgraph is empty. -/
@[simp] theorem cdagOn_empty : cdagOn G ∅ = 1 := by
  classical simp [cdagOn, subgraphsOn]

private theorem prod_blocks {ι : Type*} [DecidableEq V] (I : Finset ι) (D : ι → Finset V)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    (closed : ∀ i, ∀ x ∈ D i, ∀ y, G.Adj x y → y ∈ D i) :
    cdagOn G (I.biUnion D) = ∏ i ∈ I, cdagOn G (D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hd : Disjoint (D i) (I.biUnion D) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      intro j hj
      exact sep i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    rw [biUnion_insert, prod_insert hi, cdagOn_union G _ _ hd, ih]
    · intro a ha b hb
      exact sep _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
    · intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
      exact ⟨fun e ↦ disjoint_left.mp hd (closed i x hx y e) hy,
        fun e ↦ disjoint_left.mp hd hx (mem_biUnion.mpr ⟨j, hj, closed j y hyj x e⟩)⟩

private theorem ancestor_comparable (hp : Relator.LeftUnique G.Adj) {a b x : V}
    (p : ReflTransGen G.Adj a x) (q : ReflTransGen G.Adj b x) :
    ReflTransGen G.Adj a b ∨ ReflTransGen G.Adj b a := by
  induction p with
  | refl => exact Or.inr q
  | tail p e ih =>
    rcases q.cases_tail with rfl | ⟨y, q, f⟩
    · exact Or.inl (p.tail e)
    · obtain rfl := hp f e
      exact ih q

end Components

private theorem desc_closed (r : V) (x : V) (hx : x ∈ extendedDescendants G r)
    (y : V) (e : G.Adj x y) : y ∈ extendedDescendants G r :=
  mem_extendedDescendants.mpr ((mem_extendedDescendants.mp hx).tail e)

/-- In a digraph in which every vertex has at most one parent (`Relator.LeftUnique G.Adj`),
the extended descendant sets of distinct roots are disjoint. -/
theorem root_subtrees_disjoint [DecidableRel G.Adj] (hp : Relator.LeftUnique G.Adj) {r s : V}
    (hr : r ∈ roots G) (hs : s ∈ roots G) (hne : r ≠ s) :
    Disjoint (extendedDescendants G r) (extendedDescendants G s) := by
  classical
  have noPath {a b : V} (hb : b ∈ roots G) (ne : a ≠ b) (p : ReflTransGen G.Adj a b) : False := by
    rcases p.cases_tail with h | ⟨t, _, e⟩
    · exact ne h.symm
    · exact mem_roots.mp hb t e
  apply disjoint_left.mpr
  intro x hx hy
  exact (ancestor_comparable G hp (mem_extendedDescendants.mp hx)
    (mem_extendedDescendants.mp hy)).elim (noPath hs hne) (noPath hr hne.symm)

/-- Every vertex of a finite acyclic graph is a descendant of a root. -/
theorem root_subtrees_cover [DecidableEq V] [DecidableRel G.Adj] (hw : G.IsAcyclic) :
    (roots G).biUnion (extendedDescendants G) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  induction x using (isAcyclic_iff_wellFounded.mp hw).induction with
  | h x ih =>
    by_cases h : ∃ p, G.Adj p x
    · obtain ⟨p, e⟩ := h
      obtain ⟨r, hr, hp⟩ := mem_biUnion.mp (ih p e)
      exact mem_biUnion.mpr ⟨r, hr, desc_closed G r p hp x e⟩
    · exact mem_biUnion.mpr ⟨x, by simpa [roots] using h, mem_extendedDescendants.mpr .refl⟩

/-- The subtree count at `v` is the count induced on `v` and all its descendants. -/
noncomputable def subtreeCount (v : V) : ℕ := cdagOn G (extendedDescendants G v)

/-- In a finite acyclic digraph in which every vertex has at most one parent, the count is the
product of the subtree counts over all roots. When `V` has no vertices, the product is empty and
the count is 1. -/
theorem cdag_forest [DecidableRel G.Adj] (hw : G.IsAcyclic) (hp : Relator.LeftUnique G.Adj) :
    cdag G = ∏ r ∈ roots G, subtreeCount G r := by
  classical
  change cdagOn G univ = _
  rw [← root_subtrees_cover G hw]
  exact prod_blocks G _ _ (fun _ hr _ hs hne ↦ root_subtrees_disjoint G hp hr hs hne)
    (desc_closed G)

omit [Fintype V] in
private theorem no_return (hw : G.IsAcyclic) {v w : V} (e : G.Adj v w) : ¬ ReflTransGen G.Adj w v :=
  fun p ↦ hw v (TransGen.head' e p)

private theorem child_subtrees_disjoint (hw : G.IsAcyclic) (hp : Relator.LeftUnique G.Adj)
    {v a b : V} (ea : G.Adj v a) (eb : G.Adj v b) (hne : a ≠ b) :
    Disjoint (extendedDescendants G a) (extendedDescendants G b) := by
  have noPath {i j : V} (ei : G.Adj v i) (ej : G.Adj v j)
      (ne : i ≠ j) (p : ReflTransGen G.Adj i j) :
      False := by
    rcases p.cases_tail with h | ⟨k, pk, ek⟩
    · exact ne h.symm
    · obtain rfl := hp ej ek
      exact no_return G hw ei pk
  apply disjoint_left.mpr
  intro x hx hy
  exact (ancestor_comparable G hp (mem_extendedDescendants.mp hx)
    (mem_extendedDescendants.mp hy)).elim (noPath ea eb hne) (noPath eb ea hne.symm)

private theorem child_subtrees_cover [DecidableEq V] [DecidableRel G.Adj]
    (hw : G.IsAcyclic) (v : V) :
    (G.childrenOf v).biUnion (extendedDescendants G) = (extendedDescendants G v).erase v := by
  classical
  ext x
  simp only [mem_biUnion, mem_childrenOf, mem_extendedDescendants, mem_erase]
  constructor
  · rintro ⟨w, e, p⟩
    exact ⟨fun h ↦ no_return G hw e (h ▸ p), p.head e⟩
  · rintro ⟨hne, p⟩
    exact p.cases_head.resolve_left hne.symm

private theorem without_subtree_root {v : V} {S : Finset V}
    (h : S ∈ subgraphsOn G (extendedDescendants G v)) (hn : v ∉ S) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have p := mem_extendedDescendants.mp (((mem_subgraphsOn G).mp h).1 hx)
  apply hn
  induction p with
  | refl => exact hx
  | tail p e ih => exact ih (((mem_subgraphsOn G).mp h).2 _ hx _ (mem_extendedDescendants.mpr p) e)

private theorem subtree_split [DecidableEq V] (hw : G.IsAcyclic) (v : V) :
    subtreeCount G v = 1 + cdagOn G ((extendedDescendants G v).erase v) := by
  classical
  let D := extendedDescendants G v
  let F := subgraphsOn G D
  have hv : v ∈ D := mem_extendedDescendants.mpr .refl
  have hempty : F.filter (v ∉ ·) = {∅} := by
    ext S
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ ↦ without_subtree_root G h hn, fun h ↦ h ▸ by simp [F, mem_subgraphsOn]⟩
  have hfull : (F.filter (v ∈ ·)).card = cdagOn G (D.erase v) := by
    apply card_nbij' (fun S ↦ S.erase v) (insert v)
    · intro S hs
      obtain ⟨hs, _⟩ := mem_filter.mp hs
      obtain ⟨sb, h⟩ := (mem_subgraphsOn G).mp hs
      refine (mem_subgraphsOn G).mpr ⟨erase_subset_erase _ sb, ?_⟩
      intro x hx u hu e
      exact mem_erase.mpr ⟨(mem_erase.mp hu).1,
        h _ (mem_erase.mp hx).2 _ (mem_erase.mp hu).2 e⟩
    · intro T ht
      obtain ⟨tb, h⟩ := (mem_subgraphsOn G).mp ht
      refine mem_filter.mpr ⟨(mem_subgraphsOn G).mpr ⟨insert_subset hv (tb.trans (erase_subset ..)),
        ?_⟩, mem_insert_self ..⟩
      intro x hx u hu e
      rcases mem_insert.mp hx with rfl | hx
      · exact (no_return G hw e (mem_extendedDescendants.mp hu)).elim
      · by_cases he : u = v
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (h x hx u (mem_erase.mpr ⟨he, hu⟩) e)
    · intro S hs
      exact insert_erase (mem_filter.mp hs).2
    · intro T ht
      exact erase_insert (fun hv ↦ notMem_erase v D (((mem_subgraphsOn G).mp ht).1 hv))
  have hsum := card_filter_add_card_filter_not (s := F) (v ∈ ·)
  rw [hempty, card_singleton, hfull, add_comm] at hsum
  exact hsum.symm

/-- In a finite acyclic digraph in which every vertex has at most one parent, a consistent set
of the subtree at `v` either omits `v` and is empty, or contains `v` and chooses a consistent
set independently in each child's subtree (Algorithm 1). -/
theorem subtreeCount_eq_one_add_prod [DecidableRel G.Adj] (hw : G.IsAcyclic)
    (hp : Relator.LeftUnique G.Adj) (v : V) :
    subtreeCount G v = 1 + ∏ w ∈ G.childrenOf v, subtreeCount G w := by
  classical
  rw [subtree_split G hw v, ← child_subtrees_cover G hw v]
  congr 1
  exact prod_blocks G _ _ (fun _ ha _ hb ne ↦
    child_subtrees_disjoint G hw hp (mem_childrenOf.mp ha) (mem_childrenOf.mp hb) ne)
    (desc_closed G)

/-- For a rooted tree the whole graph is the root's subtree; its nonempty consistent sets
are counted by independent choices at the children of the root. -/
theorem cdag_of_isRootedTree [DecidableRel G.Adj] {r : V} (h : G.IsRootedTree r) :
    cdag G = 1 + ∏ w ∈ G.childrenOf r, subtreeCount G w := by
  have hp : Relator.LeftUnique G.Adj := by
    intro a b v ea eb
    by_cases hv : v = r
    · exact (h.2.1 a (hv ▸ ea)).elim
    · exact (h.2.2.1 v hv).unique ea eb
  have cover : extendedDescendants G r = univ :=
    eq_univ_of_forall fun v ↦ mem_extendedDescendants.mpr (h.2.2.2 v)
  change cdagOn G univ = _
  simpa only [subtreeCount, cover] using subtreeCount_eq_one_add_prod G h.1 hp r

/-- In an acyclic digraph, suppose no edge from outside `extendedDescendants G v` enters a
strict descendant of `v`. The strict descendants then form a branching component whose count
multiplies only the branch that includes `v` (Equation 3). -/
theorem cdag_branching [DecidableEq V] (hw : G.IsAcyclic) (v : V)
    (hinge : ∀ x ∉ extendedDescendants G v, ∀ y ∈ (extendedDescendants G v).erase v, ¬ G.Adj x y) :
    cdag G = cdagOn G (extendedDescendants G v)ᶜ +
      cdagOn G ((extendedDescendants G v).erase v) *
      cdagOn G (((extendedDescendants G v).erase v)ᶜ \ extendedAncestors G v) := by
  let D := extendedDescendants G v
  let A := extendedAncestors G v
  let B := D.erase v
  let C := Bᶜ \ A
  have hv : v ∈ A := mem_extendedAncestors.mpr .refl
  have ba : ∀ {x}, x ∈ B → x ∉ A := by
    intro x hx ha
    obtain ⟨ne, p⟩ := mem_erase.mp hx
    obtain h | ⟨w, e, q⟩ := (mem_extendedDescendants.mp p).cases_head
    · exact ne h.symm
    · exact no_return G hw e (q.trans (mem_extendedAncestors.mp ha))
  have cover : Aᶜ = B ∪ C := by
    ext x
    simp only [C, mem_union, mem_sdiff, mem_compl]
    by_cases h : x ∈ B <;> simp [h, ba]
  have hd : Disjoint B C := disjoint_left.mpr fun _ hb hc ↦
    mem_compl.mp (mem_sdiff.mp hc).1 hb
  have outside {x} (hx : x ∈ C) : x ∉ D := by
    intro h
    exact mem_compl.mp (mem_sdiff.mp hx).1 (mem_erase.mpr ⟨fun eq ↦ (mem_sdiff.mp hx).2
      (eq ▸ hv), h⟩)
  rw [cdag_pivot G v]
  congr 1
  change cdagOn G Aᶜ = cdagOn G B * cdagOn G C
  rw [cover]
  exact cdagOn_union G B C hd fun x hx y hy ↦
    ⟨fun e ↦ outside hy (desc_closed G v x (mem_erase.mp hx).2 y e), hinge y (outside hy) x hx⟩

end Digraph
