/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Counting consistent subgraphs

An edge points from a parent to a child. A consistent induced subgraph is specified by its
vertex set: it contains every parent of each of its vertices. Deleting vertices restricts
both endpoints of the edge relation; deleted vertices are not retained as isolated vertices.

## Reference

* Y. Peng, Y. Jiang and P. Radivojac, *Enumerating consistent sub-graphs of directed acyclic
  graphs: an insight into biomedical ontologies*, Bioinformatics 34(13) (2018), i313,
  §§3.3–5.2, <https://doi.org/10.1093/bioinformatics/bty268>.
-/

@[expose] public section

namespace ConsistentSubgraphs

open Finset Relation

variable {V : Type*} (E : V → V → Prop)

/-- A vertex set is consistent if it contains every parent of each of its vertices. -/
def IsConsistent (S : Finset V) : Prop := ∀ v ∈ S, ∀ u, E u v → u ∈ S

/-- Closing under single edges is equivalent to closing under paths of arbitrary length. -/
theorem isConsistent_iff_reachable (S : Finset V) :
    IsConsistent E S ↔ ∀ v ∈ S, ∀ u, ReflTransGen E u v → u ∈ S := by
  constructor
  · intro h v hv u p
    exact p.head_induction_on hv fun e _ ih ↦ h _ ih _ e
  · intro h v hv u e
    exact h _ hv _ (.single e)

/-- The reversed graph has the same vertices and the opposite edge orientation. -/
def reverse (u v : V) : Prop := E v u

/-- A finite relation is acyclic when following parents is well-founded. -/
abbrev Acyclic := WellFounded E

/-- The members of the powerset of `B` consistent for the graph induced on `B`. -/
noncomputable def subgraphsOn (B : Finset V) : Finset (Finset V) := by
  classical
  exact B.powerset.filter fun S ↦ ∀ v ∈ S, ∀ u ∈ B, E u v → u ∈ S

/-- Membership in the induced family restricts the parent condition to the remaining vertices. -/
theorem mem_subgraphsOn {B S : Finset V} : S ∈ subgraphsOn E B ↔
    S ⊆ B ∧ ∀ v ∈ S, ∀ u ∈ B, E u v → u ∈ S := by
  classical
  simp [subgraphsOn]

/-- The number of consistent subgraphs of the graph induced on `B`. -/
noncomputable def cdagOn (B : Finset V) : ℕ := (subgraphsOn E B).card

/-- On finite vertex types, well-foundedness is equivalent to the absence of directed cycles. -/
theorem acyclic_iff_no_cycle [Finite V] : Acyclic E ↔ ∀ v, ¬ TransGen E v v := by
  constructor
  · intro h v
    exact h.transGen.irrefl.irrefl v
  · intro h
    let : Std.Irrefl (TransGen E) := ⟨h⟩
    exact (Finite.wellFounded_of_trans_of_irrefl (TransGen E)).mono fun _ _ e ↦ .single e

variable [Fintype V]

/-- All consistent induced subgraphs, represented by their vertex sets. -/
noncomputable def consistentSubgraphs : Finset (Finset V) := subgraphsOn E univ

variable {E} in
/-- Membership in the full family is exactly the true-path rule. -/
@[simp] theorem mem_consistentSubgraphs {S : Finset V} :
    S ∈ consistentSubgraphs E ↔ IsConsistent E S := by
  simp [consistentSubgraphs, mem_subgraphsOn, IsConsistent]

/-- The count of consistent subgraphs, including the empty and full subgraphs. -/
noncomputable def cdag : ℕ := (consistentSubgraphs E).card

/-- The ancestors of a vertex, including the vertex itself. -/
noncomputable def extendedAncestors (u : V) : Finset V := by
  classical exact univ.filter fun v ↦ ReflTransGen E v u

/-- The descendants of a vertex, including the vertex itself. -/
noncomputable def extendedDescendants (u : V) : Finset V := by
  classical exact univ.filter fun v ↦ ReflTransGen E u v

/-- The immediate predecessors of a vertex. -/
noncomputable def parents (v : V) : Finset V := by classical exact univ.filter (E · v)

/-- The immediate successors of a vertex. -/
noncomputable def children (v : V) : Finset V := by classical exact univ.filter (E v)

/-- Vertices without parents. -/
noncomputable def roots : Finset V := by classical exact univ.filter fun v ↦ ∀ u, ¬ E u v

/-- Vertices without children. -/
noncomputable def leaves : Finset V := roots (reverse E)

variable {E} in
/-- Membership in the extended ancestors means reachability to the pivot. -/
@[simp] theorem mem_extendedAncestors {u x : V} :
    x ∈ extendedAncestors E u ↔ ReflTransGen E x u := by classical simp [extendedAncestors]

variable {E} in
/-- Membership in the extended descendants means reachability from the pivot. -/
@[simp] theorem mem_extendedDescendants {u x : V} :
    x ∈ extendedDescendants E u ↔ ReflTransGen E u x := by classical simp [extendedDescendants]

/-- Complement reverses the true-path rule when every edge is reversed. -/
theorem isConsistent_iff_reverse_compl [DecidableEq V] (S : Finset V) :
    IsConsistent E S ↔ IsConsistent (reverse E) Sᶜ := by
  simp only [IsConsistent, reverse, mem_compl]
  constructor
  · intro h v hv u e hu
    exact hv (h _ hu _ e)
  · intro h v hv u e
    by_contra hu
    exact h _ hu _ e hv

/-- Reversing all edges preserves the count of consistent subgraphs. -/
theorem cdag_reverse : cdag E = cdag (reverse E) := by
  classical
  apply card_nbij' (·ᶜ) (·ᶜ)
  · intro S h
    exact mem_consistentSubgraphs.mpr ((isConsistent_iff_reverse_compl E S).mp
      (mem_consistentSubgraphs.mp h))
  · intro S h
    exact mem_consistentSubgraphs.mpr ((isConsistent_iff_reverse_compl (reverse E) S).mp
      (mem_consistentSubgraphs.mp h))
  · exact fun S _ ↦ compl_compl S
  · exact fun S _ ↦ compl_compl S

section Pivot

variable [DecidableEq V]

/-- Omitting the pivot is equivalent to deleting all its descendants (Lemma 4.1). -/
theorem card_omitting (u : V) :
    ((consistentSubgraphs E).filter (u ∉ ·)).card = cdagOn E (extendedDescendants E u)ᶜ := by
  unfold cdagOn
  congr 1
  ext S
  simp only [mem_filter, mem_consistentSubgraphs, mem_subgraphsOn, mem_compl,
    mem_extendedDescendants]
  constructor
  · rintro ⟨h, hu⟩
    exact ⟨fun v hv ↦ mem_compl.mpr fun p ↦ hu
      ((isConsistent_iff_reachable E S).mp h v hv u (mem_extendedDescendants.mp p)),
      fun v hv x _ e ↦ h v hv x e⟩
  · rintro ⟨hB, h⟩
    have hn (v) (hv : v ∈ S) : ¬ ReflTransGen E u v := fun p ↦
      mem_compl.mp (hB hv) (mem_extendedDescendants.mpr p)
    exact ⟨fun v hv x e ↦ h v hv x (fun p ↦ hn v hv (p.tail e)) e,
      fun hu ↦ hn u hu .refl⟩

/-- Including the pivot forces its ancestors and leaves the complement free (Lemma 4.2). -/
theorem card_containing (u : V) :
    ((consistentSubgraphs E).filter (u ∈ ·)).card = cdagOn E (extendedAncestors E u)ᶜ := by
  classical
  let A := extendedAncestors E u
  have hu : u ∈ A := mem_extendedAncestors.mpr .refl
  have hA : IsConsistent E A := fun _ hv _ e ↦
    mem_extendedAncestors.mpr ((mem_extendedAncestors.mp hv).head e)
  have forced {S : Finset V} (h : IsConsistent E S) (hs : u ∈ S) : A ⊆ S :=
    fun _ hx ↦ (isConsistent_iff_reachable E S).mp h _ hs _ (mem_extendedAncestors.mp hx)
  apply card_nbij' (· \ A) (· ∪ A)
  · intro S hs
    obtain ⟨h, _⟩ := mem_filter.mp hs
    refine (mem_subgraphsOn E).mpr ⟨fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
    intro v hv x hx e
    exact mem_sdiff.mpr ⟨(mem_consistentSubgraphs.mp h) _ (mem_sdiff.mp hv).1 _ e,
      mem_compl.mp hx⟩
  · intro T ht
    obtain ⟨_, h⟩ := (mem_subgraphsOn E).mp ht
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
    have sub := ((mem_subgraphsOn E).mp ht).1
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun hx ↦ ⟨Or.inl hx, mem_compl.mp (sub hx)⟩⟩

/-- Splitting on the pivot yields the sum of the two induced counts (Equation 1). -/
theorem cdag_pivot (u : V) :
    cdag E = cdagOn E (extendedDescendants E u)ᶜ + cdagOn E (extendedAncestors E u)ᶜ := by
  rw [← card_omitting, ← card_containing, add_comm]
  exact (card_filter_add_card_filter_not _).symm

/-- Removing the pivot and its descendants always removes at least one vertex. -/
theorem card_delete_descendants_le (u : V) :
    (extendedDescendants E u)ᶜ.card ≤ Fintype.card V - 1 := by
  rw [card_compl]
  have := card_pos.mpr ⟨u, mem_extendedDescendants.mpr (.refl : ReflTransGen E u u)⟩
  omega

/-- Two distinct parents of a loopless pivot force a drop of at least three vertices. -/
theorem card_delete_ancestors_le {u p q : V} (hloop : ¬ E u u) (hp : E p u) (hq : E q u)
    (hne : p ≠ q) : (extendedAncestors E u)ᶜ.card ≤ Fintype.card V - 3 := by
  have hpu : p ≠ u := fun h ↦ hloop (h ▸ hp)
  have hqu : q ≠ u := fun h ↦ hloop (h ▸ hq)
  have sub : {p, q, u} ⊆ extendedAncestors E u := by
    simp [insert_subset_iff, ReflTransGen.single hp, ReflTransGen.single hq, ReflTransGen.refl]
  have hcard := card_le_card sub
  simp [hne, hpu, hqu] at hcard
  rw [card_compl]
  omega

/-- At a multi-parent pivot in a DAG the two branch sizes are at most `n - 1` and `n - 3`. -/
theorem pivot_size_drop (hw : Acyclic E) (u : V) (hm : 2 ≤ (parents E u).card) :
    (extendedDescendants E u)ᶜ.card ≤ Fintype.card V - 1 ∧
    (extendedAncestors E u)ᶜ.card ≤ Fintype.card V - 3 := by
  classical
  obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.mp hm
  exact ⟨card_delete_descendants_le E u, card_delete_ancestors_le E (hw.irrefl.irrefl u)
    (mem_filter.mp hp).2 (mem_filter.mp hq).2 ne⟩

end Pivot

/-- Every subset of roots is consistent, giving a lower bound even for cyclic graphs. -/
theorem two_pow_card_roots_le : 2 ^ (roots E).card ≤ cdag E := by
  classical
  rw [← card_powerset]
  apply card_le_card
  intro S hS
  refine mem_consistentSubgraphs.mpr fun v hv u e ↦ False.elim ?_
  have h := mem_powerset.mp hS hv
  exact (mem_filter.mp h).2 u e

/-- By reversal, the number of leaves gives a second exponential lower bound. -/
theorem two_pow_card_leaves_le : 2 ^ (leaves E).card ≤ cdag E := by
  rw [cdag_reverse E]
  exact two_pow_card_roots_le (reverse E)

/-- The count is at most the size of the full powerset. -/
theorem cdag_le_two_pow_card : cdag E ≤ 2 ^ Fintype.card V := by
  classical
  rw [← card_univ, ← card_powerset]
  exact card_le_card fun S _ ↦ mem_powerset.mpr (subset_univ S)

/-- In a discrete graph every vertex subset is consistent. -/
theorem cdag_discrete : cdag (fun _ _ : V ↦ False) = 2 ^ Fintype.card V := by
  classical
  simp [cdag, consistentSubgraphs, subgraphsOn]

/-- On a finite decidable relation, the count can be checked by exhaustive enumeration. -/
theorem cdag_eq_filter [DecidableEq V] [DecidableRel E] : cdag E =
    (univ.powerset.filter fun S : Finset V ↦ ∀ v ∈ S, ∀ u, E u v → u ∈ S).card := by
  unfold cdag
  congr 1
  ext S
  simp [IsConsistent]

/-- Edges of the directed chain join consecutive indices without wrapping at the end. -/
def chain (n : ℕ) (i j : Fin n) : Prop := i.val + 1 = j.val

private theorem chain_reach {n : ℕ} {i j : Fin n} (h : i.val ≤ j.val) :
    ReflTransGen (chain n) i j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  induction k generalizing j with
  | zero => exact (Fin.ext (by omega) : i = j) ▸ ReflTransGen.refl
  | succ k ih =>
    let t : Fin n := ⟨i.val + k, by omega⟩
    exact (ih (j := t) (by dsimp [t]; omega) rfl).tail (by dsimp [chain, t]; omega)

/-- The consistent sets of a directed chain are its `n + 1` initial segments. -/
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
      mem_seg.mpr (by have := mem_seg.mp hj; unfold chain at e; omega)
  · exact fun S h ↦ seg_cut (mem_consistentSubgraphs.mp h)
  · intro k hk
    have hkn := mem_range.mp hk
    apply Nat.le_antisymm (Finset.sup_le fun _ hi ↦ mem_seg.mp hi)
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      let i : Fin n := ⟨k, by omega⟩
      exact le_sup (f := fun j : Fin n ↦ j.val + 1) (mem_seg.mpr (Nat.lt_succ_self i.val))

/-- The empty and the full vertex sets both satisfy the true-path rule. -/
theorem empty_univ_consistent : IsConsistent E ∅ ∧ IsConsistent E univ := by
  simp [IsConsistent]

section Components

omit [Fintype V]

private theorem restrict_mem {B C S : Finset V} [DecidableEq V] (h : S ∈ subgraphsOn E B)
    (sub : C ⊆ B) : S ∩ C ∈ subgraphsOn E C := by
  refine (mem_subgraphsOn E).mpr ⟨inter_subset_right, ?_⟩
  intro v hv u hu e
  exact mem_inter.mpr ⟨((mem_subgraphsOn E).mp h).2 _ (mem_inter.mp hv).1 _ (sub hu) e, hu⟩

/-- Disjoint induced subgraphs with no edges between them contribute independent factors. -/
theorem cdagOn_union [DecidableEq V] (B C : Finset V) (hd : Disjoint B C)
    (sep : ∀ b ∈ B, ∀ c ∈ C, ¬ E b c ∧ ¬ E c b) :
    cdagOn E (B ∪ C) = cdagOn E B * cdagOn E C := by
  unfold cdagOn
  rw [← card_product]
  apply card_nbij' (fun S ↦ (S ∩ B, S ∩ C)) (fun p ↦ p.1 ∪ p.2)
  · intro S h
    exact mem_product.mpr ⟨restrict_mem E h subset_union_left,
      restrict_mem E h subset_union_right⟩
  · rintro ⟨S, T⟩ h
    obtain ⟨hs, ht⟩ := mem_product.mp h
    obtain ⟨sb, hs⟩ := (mem_subgraphsOn E).mp hs
    obtain ⟨tc, ht⟩ := (mem_subgraphsOn E).mp ht
    refine (mem_subgraphsOn E).mpr ⟨union_subset_union sb tc, ?_⟩
    intro v hv u hu e
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hu with hu | hu
    · exact mem_union_left _ (hs _ hv _ hu e)
    · exact ((sep _ (sb hv) _ hu).2 e).elim
    · exact ((sep _ hu _ (tc hv)).1 e).elim
    · exact mem_union_right _ (ht _ hv _ hu e)
  · intro S h
    exact (inter_union_distrib_left S B C).symm.trans
      (inter_eq_left.mpr ((mem_subgraphsOn E).mp h).1)
  · rintro ⟨S, T⟩ h
    obtain ⟨hs, ht⟩ := mem_product.mp h
    have sb := ((mem_subgraphsOn E).mp hs).1
    have tc := ((mem_subgraphsOn E).mp ht).1
    apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union]
    · exact ⟨fun ⟨h, hb⟩ ↦ h.resolve_right (fun ht ↦ disjoint_left.mp hd hb (tc ht)),
        fun hs ↦ ⟨Or.inl hs, sb hs⟩⟩
    · exact ⟨fun ⟨h, hc⟩ ↦ h.resolve_left (fun hs ↦ disjoint_left.mp hd (sb hs) hc),
        fun ht ↦ ⟨Or.inr ht, tc ht⟩⟩

/-- With no vertices, the only consistent subgraph is empty. -/
@[simp] theorem cdagOn_empty : cdagOn E ∅ = 1 := by
  classical simp [cdagOn, subgraphsOn]

private theorem prod_blocks {ι : Type*} [DecidableEq V] (I : Finset ι) (D : ι → Finset V)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    (closed : ∀ i, ∀ x ∈ D i, ∀ y, E x y → y ∈ D i) :
    cdagOn E (I.biUnion D) = ∏ i ∈ I, cdagOn E (D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hd : Disjoint (D i) (I.biUnion D) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      intro j hj
      exact sep i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    rw [biUnion_insert, prod_insert hi, cdagOn_union E _ _ hd, ih]
    · intro a ha b hb
      exact sep _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
    · intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
      exact ⟨fun e ↦ disjoint_left.mp hd (closed i x hx y e) hy,
        fun e ↦ disjoint_left.mp hd hx (mem_biUnion.mpr ⟨j, hj, closed j y hyj x e⟩)⟩

/-- A directed forest has at most one parent at each vertex; acyclicity is separate. -/
def HasUniqueParents : Prop := ∀ ⦃p q v⦄, E p v → E q v → p = q

private theorem ancestor_comparable (hp : HasUniqueParents E) {a b x : V}
    (p : ReflTransGen E a x) (q : ReflTransGen E b x) :
    ReflTransGen E a b ∨ ReflTransGen E b a := by
  induction p with
  | refl => exact Or.inr q
  | tail p e ih =>
    rcases q.cases_tail with rfl | ⟨y, q, f⟩
    · exact Or.inl (p.tail e)
    · obtain rfl := hp f e
      exact ih q

end Components

private theorem desc_closed (r : V) (x : V) (hx : x ∈ extendedDescendants E r)
    (y : V) (e : E x y) : y ∈ extendedDescendants E r :=
  mem_extendedDescendants.mpr ((mem_extendedDescendants.mp hx).tail e)

/-- Distinct roots of a graph with at most one parent have disjoint descendant sets. -/
theorem root_subtrees_disjoint (hp : HasUniqueParents E) {r s : V}
    (hr : r ∈ roots E) (hs : s ∈ roots E) (hne : r ≠ s) :
    Disjoint (extendedDescendants E r) (extendedDescendants E s) := by
  classical
  have noPath {a b : V} (hb : b ∈ roots E) (ne : a ≠ b) (p : ReflTransGen E a b) : False := by
    rcases p.cases_tail with h | ⟨t, _, e⟩
    · exact ne h.symm
    · exact (mem_filter.mp hb).2 t e
  apply disjoint_left.mpr
  intro x hx hy
  exact (ancestor_comparable E hp (mem_extendedDescendants.mp hx)
    (mem_extendedDescendants.mp hy)).elim (noPath hs hne) (noPath hr hne.symm)

/-- Every vertex of a finite acyclic graph is a descendant of a root. -/
theorem root_subtrees_cover [DecidableEq V] (hw : Acyclic E) :
    (roots E).biUnion (extendedDescendants E) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  induction x using hw.induction with
  | h x ih =>
    by_cases h : ∃ p, E p x
    · obtain ⟨p, e⟩ := h
      obtain ⟨r, hr, hp⟩ := mem_biUnion.mp (ih p e)
      exact mem_biUnion.mpr ⟨r, hr, desc_closed E r p hp x e⟩
    · exact mem_biUnion.mpr ⟨x, by simpa [roots] using h, mem_extendedDescendants.mpr .refl⟩

/-- The subtree count at `v` is the count induced on `v` and all its descendants. -/
noncomputable def subtreeCount (v : V) : ℕ := cdagOn E (extendedDescendants E v)

/-- A forest factors over its roots, including the empty forest (empty product). -/
theorem cdag_forest (hw : Acyclic E) (hp : HasUniqueParents E) :
    cdag E = ∏ r ∈ roots E, subtreeCount E r := by
  classical
  change cdagOn E univ = _
  rw [← root_subtrees_cover E hw]
  exact prod_blocks E _ _ (fun _ hr _ hs hne ↦ root_subtrees_disjoint E hp hr hs hne)
    (desc_closed E)

omit [Fintype V] in
private theorem no_return (hw : Acyclic E) {v w : V} (e : E v w) : ¬ ReflTransGen E w v :=
  fun p ↦ hw.transGen.irrefl.irrefl v (TransGen.head' e p)

private theorem child_subtrees_disjoint (hw : Acyclic E) (hp : HasUniqueParents E)
    {v a b : V} (ea : E v a) (eb : E v b) (hne : a ≠ b) :
    Disjoint (extendedDescendants E a) (extendedDescendants E b) := by
  have noPath {i j : V} (ei : E v i) (ej : E v j) (ne : i ≠ j) (p : ReflTransGen E i j) :
      False := by
    rcases p.cases_tail with h | ⟨k, pk, ek⟩
    · exact ne h.symm
    · obtain rfl := hp ej ek
      exact no_return E hw ei pk
  apply disjoint_left.mpr
  intro x hx hy
  exact (ancestor_comparable E hp (mem_extendedDescendants.mp hx)
    (mem_extendedDescendants.mp hy)).elim (noPath ea eb hne) (noPath eb ea hne.symm)

private theorem child_subtrees_cover [DecidableEq V] (hw : Acyclic E) (v : V) :
    (children E v).biUnion (extendedDescendants E) = (extendedDescendants E v).erase v := by
  classical
  ext x
  simp only [mem_biUnion, children, mem_filter, mem_univ, true_and, mem_extendedDescendants,
    mem_erase]
  constructor
  · rintro ⟨w, e, p⟩
    exact ⟨fun h ↦ no_return E hw e (h ▸ p), p.head e⟩
  · rintro ⟨hne, p⟩
    exact p.cases_head.resolve_left hne.symm

private theorem without_subtree_root {v : V} {S : Finset V}
    (h : S ∈ subgraphsOn E (extendedDescendants E v)) (hn : v ∉ S) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have p := mem_extendedDescendants.mp (((mem_subgraphsOn E).mp h).1 hx)
  apply hn
  induction p with
  | refl => exact hx
  | tail p e ih => exact ih (((mem_subgraphsOn E).mp h).2 _ hx _ (mem_extendedDescendants.mpr p) e)

private theorem subtree_split [DecidableEq V] (hw : Acyclic E) (v : V) :
    subtreeCount E v = 1 + cdagOn E ((extendedDescendants E v).erase v) := by
  classical
  let D := extendedDescendants E v
  let F := subgraphsOn E D
  have hv : v ∈ D := mem_extendedDescendants.mpr .refl
  have hempty : F.filter (v ∉ ·) = {∅} := by
    ext S
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨h, hn⟩ ↦ without_subtree_root E h hn, fun h ↦ h ▸ by simp [F, mem_subgraphsOn]⟩
  have hfull : (F.filter (v ∈ ·)).card = cdagOn E (D.erase v) := by
    apply card_nbij' (fun S ↦ S.erase v) (insert v)
    · intro S hs
      obtain ⟨hs, _⟩ := mem_filter.mp hs
      obtain ⟨sb, h⟩ := (mem_subgraphsOn E).mp hs
      refine (mem_subgraphsOn E).mpr ⟨erase_subset_erase _ sb, ?_⟩
      intro x hx u hu e
      exact mem_erase.mpr ⟨(mem_erase.mp hu).1,
        h _ (mem_erase.mp hx).2 _ (mem_erase.mp hu).2 e⟩
    · intro T ht
      obtain ⟨tb, h⟩ := (mem_subgraphsOn E).mp ht
      refine mem_filter.mpr ⟨(mem_subgraphsOn E).mpr ⟨insert_subset hv (tb.trans (erase_subset ..)),
        ?_⟩, mem_insert_self ..⟩
      intro x hx u hu e
      rcases mem_insert.mp hx with rfl | hx
      · exact (no_return E hw e (mem_extendedDescendants.mp hu)).elim
      · by_cases he : u = v
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (h x hx u (mem_erase.mpr ⟨he, hu⟩) e)
    · intro S hs
      exact insert_erase (mem_filter.mp hs).2
    · intro T ht
      exact erase_insert (fun hv ↦ notMem_erase v D (((mem_subgraphsOn E).mp ht).1 hv))
  have hsum := card_filter_add_card_filter_not (s := F) (v ∈ ·)
  rw [hempty, card_singleton, hfull, add_comm] at hsum
  exact hsum.symm

/-- In a forest, choosing the root of a subtree leaves independent choices at its children;
not choosing it contributes exactly the empty set (Algorithm 1). -/
theorem subtreeCount_eq_one_add_prod (hw : Acyclic E) (hp : HasUniqueParents E) (v : V) :
    subtreeCount E v = 1 + ∏ w ∈ children E v, subtreeCount E w := by
  classical
  rw [subtree_split E hw v, ← child_subtrees_cover E hw v]
  congr 1
  exact prod_blocks E _ _ (fun _ ha _ hb ne ↦
    child_subtrees_disjoint E hw hp (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne) (desc_closed E)

/-- For decidable edges, filter the powerset of the retained vertices to compute an induced
count without deciding reachability. -/
theorem cdagOn_eq_filter [DecidableEq V] [DecidableRel E] (B : Finset V) : cdagOn E B =
    (B.powerset.filter fun S ↦ ∀ v ∈ S, ∀ u ∈ B, E u v → u ∈ S).card := by
  unfold cdagOn
  congr 1
  ext S
  simp [mem_subgraphsOn]

/-- If no outside vertex enters a strict descendant, the strict descendants form a branching
component. Its count multiplies only the branch that includes the pivot (Equation 3). -/
theorem cdag_branching [DecidableEq V] (hw : Acyclic E) (v : V)
    (hinge : ∀ x ∉ extendedDescendants E v, ∀ y ∈ (extendedDescendants E v).erase v, ¬ E x y) :
    cdag E = cdagOn E (extendedDescendants E v)ᶜ +
      cdagOn E ((extendedDescendants E v).erase v) *
      cdagOn E (((extendedDescendants E v).erase v)ᶜ \ extendedAncestors E v) := by
  let D := extendedDescendants E v
  let A := extendedAncestors E v
  let B := D.erase v
  let C := Bᶜ \ A
  have hv : v ∈ A := mem_extendedAncestors.mpr .refl
  have ba : ∀ {x}, x ∈ B → x ∉ A := by
    intro x hx ha
    obtain ⟨ne, p⟩ := mem_erase.mp hx
    obtain h | ⟨w, e, q⟩ := (mem_extendedDescendants.mp p).cases_head
    · exact ne h.symm
    · exact no_return E hw e (q.trans (mem_extendedAncestors.mp ha))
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
  rw [cdag_pivot E v]
  congr 1
  change cdagOn E Aᶜ = cdagOn E B * cdagOn E C
  rw [cover]
  exact cdagOn_union E B C hd fun x hx y hy ↦
    ⟨fun e ↦ outside hy (desc_closed E v x (mem_erase.mp hx).2 y e), hinge y (outside hy) x hx⟩

end ConsistentSubgraphs
