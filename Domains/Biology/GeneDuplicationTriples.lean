/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gene duplications and rooted triples

This module defines
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.GeneTree`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.SpeciesTree`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.leafMap`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.leafCluster`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.leafClusters`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.TripAt`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.IsTripleInconsistent`,
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.duplicationCost`, and
`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.tripleInconsistencyCost`.

## Main results

`WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted.`
`geneDuplication_iff_tripleInconsistency`
relates duplication, child-image equality, and triple inconsistency under LCA reconciliation,
and relates the corresponding costs and minimizing species trees.

Source: W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca and O. Eulenstein,
"An ILP solution for the gene duplication problem", BMC Bioinformatics 12 (Suppl 1),
S14 (2011), Definitions 1–6, Theorem 1 and Corollary 1,
https://doi.org/10.1186/1471-2105-12-s1-s14.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- A finite rooted binary gene tree with at most one gene leaf per taxon. -/
structure GeneTree (X : Type*) where
  /-- The gene vertices. -/
  V : Type
  /-- There are finitely many vertices. -/
  [fintype : Fintype V]
  /-- The rooted binary tree. -/
  tree : RootedBinTree V
  /-- The injective labelling of its leaves by taxa. -/
  label : {v : V // tree.IsLeaf v} ↪ X

/-- A finite rooted binary species tree with one leaf for each taxon. -/
structure SpeciesTree (X : Type*) where
  /-- The species vertices. -/
  V : Type
  /-- There are finitely many vertices. -/
  [fintype : Fintype V]
  /-- The rooted binary tree. -/
  tree : RootedBinTree V
  /-- The bijection from taxa to species leaves. -/
  leaf : X ≃ {v : V // tree.IsLeaf v}

attribute [instance] GeneTree.fintype SpeciesTree.fintype

open Classical in
/-- The gene-to-species leaf map, extended to internal vertices by the species root.
Only its values on leaves enter the LCA reconciliation. -/
noncomputable def leafMap {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (v : G.V) : S.V :=
  if h : G.tree.IsLeaf v then (S.leaf (G.label ⟨v, h⟩)).val else S.tree.root

open Classical in
/-- The leaves descending from `u`, as a cluster of the parent-map tree. -/
noncomputable def leafCluster {V : Type*} [Fintype V] (T : RootedBinTree V)
    (u : V) : Finset V :=
  Finset.univ.filter fun x => T.IsLeaf x ∧ T.Le x u

open Classical in
/-- The descendant-leaf clusters of the same rooted tree. -/
noncomputable def leafClusters {V : Type*} [Fintype V] (T : RootedBinTree V) :
    Finset (Finset V) :=
  Finset.univ.image (leafCluster T)

/-- `t` is a displayed triple of three distinct leaves whose least common ancestor is `u`. -/
def TripAt {V : Type*} [Fintype V] (T : RootedBinTree V) (u : V)
    (t : Triplet V) : Prop :=
  T.IsLeaf t.x ∧ T.IsLeaf t.y ∧ T.IsLeaf t.z ∧
    t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z ∧
    DisplaysTriplet (leafClusters T) t ∧
    T.Le t.x u ∧ T.Le t.y u ∧ T.Le t.z u ∧
    ∀ v, T.Le t.x v → T.Le t.y v → T.Le t.z v → T.Le u v

/-- A vertex is triple-inconsistent when at least one of its gene triples is absent
from the species tree, after applying the leaf labelling. -/
def IsTripleInconsistent {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (u : G.V) : Prop :=
  ∃ t : Triplet G.V, TripAt G.tree u t ∧
    ¬ DisplaysTriplet (leafClusters S.tree)
      ⟨leafMap G S t.x, leafMap G S t.y, leafMap G S t.z⟩

/-- The duplication cost of a finite family of gene trees `G i` with a species tree `S`, for given
maps `M i` from the vertices of each `G i` to those of `S`: the sum over `i` of the gene-duplication
cost `gd` of `M i`. -/
noncomputable def duplicationCost {X ι : Type*} [Fintype ι] (G : ι → GeneTree X)
    (S : SpeciesTree X) (M : (i : ι) → (G i).V → S.V) : ℤ :=
  ∑ i, gd (G i).tree S.tree (M i)

open Classical in
/-- The collection's number of triple-inconsistent vertices. Each vertex contributes
once, regardless of how many of its triples conflict with the species tree. -/
noncomputable def tripleInconsistencyCost {X ι : Type*} [Fintype ι]
    (G : ι → GeneTree X) (S : SpeciesTree X) : ℤ :=
  ∑ i, ((Finset.univ.filter (IsTripleInconsistent (G i) S)).card : ℤ)

private theorem ancestor_zero {V : Type*} [Fintype V] (T : RootedBinTree V) (v : V) :
    T.ancestor 0 v = some v := rfl

private theorem ancestor_succ {V : Type*} [Fintype V] (T : RootedBinTree V) (k : ℕ) (v : V) :
    T.ancestor (k + 1) v = (T.ancestor k v).bind T.parent := by
  exact Function.iterate_succ_apply' _ _ _

private theorem ancestor_add {V : Type*} [Fintype V] (T : RootedBinTree V)
    (k l : ℕ) (v : V) :
    T.ancestor (k + l) v =
      Nat.iterate (fun o => Option.bind o T.parent) l (T.ancestor k v) := by
  rw [RootedBinTree.ancestor, Nat.add_comm, Function.iterate_add_apply]
  rfl

private theorem ancestor_root_succ {V : Type*} [Fintype V] (T : RootedBinTree V) (k : ℕ) :
    T.ancestor (k + 1) T.root = none := by
  rw [Nat.add_comm, ancestor_add]
  change Nat.iterate (fun o => Option.bind o T.parent) k (T.parent T.root) = none
  rw [T.parent_root]
  exact Function.iterate_fixed rfl k

private theorem root_time_unique {V : Type*} [Fintype V] (T : RootedBinTree V)
    (v : V) (k l : ℕ) (hk : T.ancestor k v = some T.root)
    (hl : T.ancestor l v = some T.root) : k = l := by
  by_contra h
  have bad : ∀ a b, T.ancestor a v = some T.root →
      T.ancestor b v = some T.root → a < b → False := by
    intro a b ha hb hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have hb' : T.ancestor (a + (d + 1)) v = some T.root := by
      simpa only [Nat.add_assoc] using hd ▸ hb
    rw [ancestor_add, ha] at hb'
    change T.ancestor (d + 1) T.root = some T.root at hb'
    rw [ancestor_root_succ] at hb'
    cases hb'
  rcases lt_or_gt_of_ne h with h | h
  · exact bad k l hk hl h
  · exact bad l k hl hk h

open Classical in
private noncomputable def depth {V : Type*} [Fintype V] (T : RootedBinTree V) (v : V) : ℕ :=
  Nat.find (T.reach_root v)

private theorem ancestor_depth {V : Type*} [Fintype V] (T : RootedBinTree V) (v : V) :
    T.ancestor (depth T v) v = some T.root := by
  classical
  exact Nat.find_spec (T.reach_root v)

private theorem depth_of_ancestor {V : Type*} [Fintype V] (T : RootedBinTree V)
    (v u : V) (k : ℕ) (h : T.ancestor k v = some u) :
    depth T v = k + depth T u := by
  apply root_time_unique T v
  · exact ancestor_depth T v
  · rw [ancestor_add, h]
    exact ancestor_depth T u

private theorem le_refl {V : Type*} [Fintype V] (T : RootedBinTree V) (v : V) : T.Le v v :=
  ⟨0, rfl⟩

private theorem le_trans {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u w : V} (hvu : T.Le v u) (huw : T.Le u w) : T.Le v w := by
  obtain ⟨k, hk⟩ := hvu
  obtain ⟨l, hl⟩ := huw
  exact ⟨k + l, by rw [ancestor_add, hk]; exact hl⟩

private theorem le_depth {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (h : T.Le v u) : depth T u ≤ depth T v := by
  obtain ⟨k, hk⟩ := h
  rw [depth_of_ancestor T v u k hk]
  omega

private theorem eq_of_le_depth {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (h : T.Le v u) (hd : depth T v = depth T u) : v = u := by
  obtain ⟨k, hk⟩ := h
  have hdepth := depth_of_ancestor T v u k hk
  have : k = 0 := by omega
  simpa only [this, ancestor_zero, Option.some.injEq] using hk

private theorem le_antisymm {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (hvu : T.Le v u) (huv : T.Le u v) : v = u := by
  exact eq_of_le_depth T hvu (Nat.le_antisymm (le_depth T huv) (le_depth T hvu))

private theorem ancestors_comparable {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u w : V} (hvu : T.Le v u) (hvw : T.Le v w) : T.Le u w ∨ T.Le w u := by
  obtain ⟨k, hk⟩ := hvu
  obtain ⟨l, hl⟩ := hvw
  rcases le_total k l with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    left
    refine ⟨d, ?_⟩
    rw [ancestor_add, hk] at hl
    exact hl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    right
    refine ⟨d, ?_⟩
    rw [ancestor_add, hl] at hk
    exact hk

private theorem child_le {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (h : v ∈ T.children u) : T.Le v u := by
  classical
  exact ⟨1, (Finset.mem_filter.mp h).2⟩

private theorem depth_child {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (h : v ∈ T.children u) : depth T v = depth T u + 1 := by
  classical
  simpa only [Nat.add_comm] using depth_of_ancestor T v u 1 (Finset.mem_filter.mp h).2

private theorem child_internal {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (h : v ∈ T.children u) : ¬ T.IsLeaf u := by
  intro hl
  rw [RootedBinTree.IsLeaf] at hl
  rw [hl] at h
  exact Finset.notMem_empty v h

private noncomputable def rank {V : Type*} [Fintype V] (T : RootedBinTree V) (v : V) : ℕ :=
  (∑ u, depth T u) - depth T v

private theorem rank_child {V : Type*} [Fintype V] (T : RootedBinTree V)
    {v u : V} (h : v ∈ T.children u) : rank T v < rank T u := by
  have hd : depth T v ≤ ∑ u, depth T u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hc := depth_child T h
  unfold rank
  omega

private theorem descendants_induction {V : Type*} [Fintype V] (T : RootedBinTree V)
    (P : V → Prop) (step : ∀ u, (∀ c ∈ T.children u, P c) → P u) (u : V) : P u := by
  induction h : rank T u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    apply step u
    intro c hc
    exact ih (rank T c) (h ▸ rank_child T hc) c rfl

open Classical in
private theorem children_pair {V : Type*} [Fintype V] (T : RootedBinTree V)
    {u : V} (hu : ¬ T.IsLeaf u) :
    ∃ a b, a ≠ b ∧ T.children u = {a, b} := by
  classical
  apply Finset.card_eq_two.mp
  rcases T.binary u with h | h
  · exact False.elim (hu (Finset.card_eq_zero.mp h))
  · exact h

private theorem descend_child {V : Type*} [Fintype V] (T : RootedBinTree V)
    {x u : V} (h : T.Le x u) (hne : x ≠ u) :
    ∃ c ∈ T.children u, T.Le x c := by
  classical
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact False.elim (hne (Option.some.inj hk))
  | succ k =>
    rw [ancestor_succ] at hk
    cases hc : T.ancestor k x with
    | none => simp only [hc, Option.bind_none] at hk; cases hk
    | some c =>
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, k, hc⟩
      simpa only [hc, Option.bind_some] using hk

private theorem leaf_descendant {V : Type*} [Fintype V] (T : RootedBinTree V)
    {x u : V} (hu : T.IsLeaf u) (h : T.Le x u) : x = u := by
  by_contra hne
  obtain ⟨c, hc, _⟩ := descend_child T h hne
  rw [hu] at hc
  exact Finset.notMem_empty c hc

private theorem lca_child_eq_iff {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {u : G.V} (hu : ¬ G.tree.IsLeaf u) :
    IsDup G.tree S.tree M u ↔ ∃ c ∈ G.tree.children u, M u = M c := by
  classical
  refine ⟨fun hd => ?_, fun h => ⟨hu, Or.inl h⟩⟩
  rcases hd.2 with h | ⟨a, ha, b, hb, hab, e, he⟩
  · exact h
  · obtain ⟨p, q, hpq, hp⟩ := children_pair G.tree hu
    have hpair : G.tree.children u = {a, b} := by
      have ha' : a = p ∨ a = q := by simpa only [hp, Finset.mem_insert,
        Finset.mem_singleton] using ha
      have hb' : b = p ∨ b = q := by simpa only [hp, Finset.mem_insert,
        Finset.mem_singleton] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hp
      · simpa only [Finset.pair_comm] using hp
      · exact False.elim (hab rfl)
    have he' := Finset.mem_inter.mp he
    have hea := (Finset.mem_filter.mp he'.1).2
    have heb := (Finset.mem_filter.mp he'.2).2
    have htop : S.tree.Le (M u) e := (hM.2 u hu).2 e (by
      intro c hc
      rcases (by simpa only [hpair, Finset.mem_insert, Finset.mem_singleton] using hc :
        c = a ∨ c = b) with rfl | rfl
      · exact hea.1
      · exact heb.1)
    exact False.elim (hea.2.2 (le_antisymm S.tree hea.2.1 htop))

private theorem exists_common_lca {V : Type*} [Fintype V] (T : RootedBinTree V)
    (A : Finset V) (hA : A.Nonempty) :
    ∃ s, (∀ a ∈ A, T.Le a s) ∧ ∀ t, (∀ a ∈ A, T.Le a t) → T.Le s t := by
  classical
  let C := Finset.univ.filter fun s => ∀ a ∈ A, T.Le a s
  have hC : C.Nonempty := ⟨T.root, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun a _ => T.reach_root a⟩⟩
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image (depth T) hC
  have hs' := (Finset.mem_filter.mp hs).2
  refine ⟨s, hs', ?_⟩
  intro t ht
  obtain ⟨a, ha⟩ := hA
  rcases ancestors_comparable T (hs' a ha) (ht a ha) with h | h
  · exact h
  · have hdt : depth T t ≤ depth T s := hmax t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    have he := eq_of_le_depth T h (Nat.le_antisymm hdt (le_depth T h))
    rw [he]
    exact le_refl T s

open Classical in
private noncomputable def lca_choice {V : Type*} [Fintype V] (T : RootedBinTree V)
    (A : Finset V) (hA : A.Nonempty) : V :=
  Classical.choose (exists_common_lca T A hA)

private theorem lca_choice_spec {V : Type*} [Fintype V] (T : RootedBinTree V)
    (A : Finset V) (hA : A.Nonempty) :
    (∀ a ∈ A, T.Le a (lca_choice T A hA)) ∧
      ∀ t, (∀ a ∈ A, T.Le a t) → T.Le (lca_choice T A hA) t :=
  Classical.choose_spec (exists_common_lca T A hA)

open Classical in
private noncomputable def reconciliation_step {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) (u : G.V)
    (rec : (c : G.V) → rank G.tree c < rank G.tree u → S.V) : S.V :=
  if hu : G.tree.IsLeaf u then leafMap G S u
  else lca_choice S.tree ((G.tree.children u).attach.image
    (fun c => rec c.1 (rank_child G.tree c.2))) (by
      obtain ⟨a, b, _, hab⟩ := children_pair G.tree hu
      have ha : a ∈ G.tree.children u := by simp only [hab, Finset.mem_insert,
        Finset.mem_singleton, true_or]
      exact ⟨rec a (rank_child G.tree ha), Finset.mem_image.mpr
        ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩)

private noncomputable def reconciliation_map {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) : G.V → S.V :=
  (measure (rank G.tree)).wf.fix (reconciliation_step G S)

private theorem reconciliation_map_spec {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) :
    IsLCAReconciliation G.tree S.tree (leafMap G S) (reconciliation_map G S) := by
  classical
  have hfix (u : G.V) : reconciliation_map G S u =
      reconciliation_step G S u (fun c _ => reconciliation_map G S c) :=
    WellFounded.fix_eq (measure (rank G.tree)).wf (reconciliation_step G S) u
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [hfix]
    simp only [reconciliation_step, dite_eq_left hu]
  · intro u hu
    rw [hfix]
    simp only [reconciliation_step, dite_eq_right hu]
    have hA : ((G.tree.children u).attach.image
        (fun c => reconciliation_map G S c.1)).Nonempty := by
      obtain ⟨a, b, _, hab⟩ := children_pair G.tree hu
      have ha : a ∈ G.tree.children u := by simp [hab]
      exact ⟨reconciliation_map G S a, Finset.mem_image.mpr
        ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hs := lca_choice_spec S.tree ((G.tree.children u).attach.image
      (fun c => reconciliation_map G S c.1)) hA
    refine ⟨?_, ?_⟩
    · intro c hc
      apply hs.1
      exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩
    · intro s hs'
      apply hs.2
      intro a ha
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      exact hs' c.1 c.2

private theorem exists_lca_family {X ι : Type*} (Gs : ι → GeneTree X)
    (S : SpeciesTree X) :
    ∃ M : (i : ι) → (Gs i).V → S.V,
      ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i) :=
  ⟨fun i => reconciliation_map (Gs i) S, fun i => reconciliation_map_spec (Gs i) S⟩

private theorem parent_ancestor {V : Type*} [Fintype V] (T : RootedBinTree V)
    {c u v : V} (hc : c ∈ T.children u) (hcv : T.Le c v) (hne : c ≠ v) : T.Le u v := by
  classical
  obtain ⟨k, hk⟩ := hcv
  cases k with
  | zero => exact False.elim (hne (Option.some.inj hk))
  | succ k =>
    refine ⟨k, ?_⟩
    simpa only [RootedBinTree.ancestor, Function.iterate_succ_apply, Option.bind_some,
      (Finset.mem_filter.mp hc).2] using hk

private theorem children_disjoint {V : Type*} [Fintype V] (T : RootedBinTree V)
    {a b u x : V} (ha : a ∈ T.children u) (hb : b ∈ T.children u) (hab : a ≠ b)
    (hxa : T.Le x a) (hxb : T.Le x b) : False := by
  have hd : depth T a = depth T b := (depth_child T ha).trans (depth_child T hb).symm
  rcases ancestors_comparable T hxa hxb with h | h
  · exact hab (eq_of_le_depth T h hd)
  · exact hab (eq_of_le_depth T h hd.symm).symm

private theorem above_siblings {V : Type*} [Fintype V] (T : RootedBinTree V)
    {a b u x y v : V} (ha : a ∈ T.children u) (hb : b ∈ T.children u) (hab : a ≠ b)
    (hxa : T.Le x a) (hyb : T.Le y b) (hxv : T.Le x v) (hyv : T.Le y v) :
    T.Le u v := by
  rcases ancestors_comparable T hxa hxv with h | h
  · apply parent_ancestor T ha h
    intro he
    exact children_disjoint T ha hb hab (he ▸ hyv) hyb
  · exact False.elim (children_disjoint T ha hb hab (le_trans T hyv h) hyb)

private theorem leaf_below {V : Type*} [Fintype V] (T : RootedBinTree V) (u : V) :
    ∃ x, T.IsLeaf x ∧ T.Le x u := by
  refine descendants_induction T (fun v => ∃ x, T.IsLeaf x ∧ T.Le x v) ?_ u
  intro v ih
  by_cases hv : T.IsLeaf v
  · exact ⟨v, hv, le_refl T v⟩
  · obtain ⟨a, b, _, hab⟩ := children_pair T hv
    have ha : a ∈ T.children v := by
      classical
      simp [hab]
    obtain ⟨x, hx, hxa⟩ := ih a ha
    exact ⟨x, hx, le_trans T hxa (child_le T ha)⟩

private theorem map_monotone {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {x u : G.V} (hxu : G.tree.Le x u) : S.tree.Le (M x) (M u) := by
  obtain ⟨k, hk⟩ := hxu
  induction k generalizing u with
  | zero =>
    have he : x = u := Option.some.inj hk
    subst u
    exact le_refl S.tree (M x)
  | succ k ih =>
    rw [ancestor_succ] at hk
    cases hc : G.tree.ancestor k x with
    | none => simp only [hc, Option.bind_none] at hk; cases hk
    | some c =>
      have hcu : c ∈ G.tree.children u := by
        classical
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by simpa only [hc, Option.bind_some] using hk⟩
      exact le_trans S.tree (ih hc) ((hM.2 u (child_internal G.tree hcu)).1 c hcu)

private theorem subtree_lca {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    (u : G.V) (s : S.V) :
    S.tree.Le (M u) s ↔ ∀ x, G.tree.IsLeaf x → G.tree.Le x u → S.tree.Le (M x) s := by
  refine ⟨fun h x _ hx => le_trans S.tree (map_monotone G S M hM hx) h, ?_⟩
  refine descendants_induction G.tree (fun v =>
    (∀ x, G.tree.IsLeaf x → G.tree.Le x v → S.tree.Le (M x) s) → S.tree.Le (M v) s) ?_ u
  intro v ih hv
  by_cases hl : G.tree.IsLeaf v
  · exact hv v hl (le_refl G.tree v)
  · apply (hM.2 v hl).2
    intro c hc
    exact ih c hc (fun x hx hxc => hv x hx (le_trans G.tree hxc (child_le G.tree hc)))

private theorem map_leaf {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {x : G.V} (hx : G.tree.IsLeaf x) : S.tree.IsLeaf (M x) := by
  rw [hM.1 x hx]
  simpa only [leafMap, dite_eq_left hx] using (S.leaf (G.label ⟨x, hx⟩)).property

private theorem map_leaf_injective {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {x y : G.V} (hx : G.tree.IsLeaf x) (hy : G.tree.IsLeaf y) (he : M x = M y) : x = y := by
  rw [hM.1 x hx, hM.1 y hy] at he
  simp only [leafMap, dite_eq_left hx, dite_eq_left hy] at he
  exact congrArg Subtype.val (G.label.injective
    (S.leaf.injective (Subtype.ext he)))

private theorem displays_iff {V : Type*} [Fintype V] (T : RootedBinTree V)
    (t : Triplet V) : DisplaysTriplet (leafClusters T) t ↔
    ∃ v, T.IsLeaf t.x ∧ T.Le t.x v ∧ T.IsLeaf t.y ∧ T.Le t.y v ∧
      ¬ (T.IsLeaf t.z ∧ T.Le t.z v) := by
  classical
  constructor
  · rintro ⟨C, hC, hx, hy, hz⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨v, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2,
      (Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).2.2,
      fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  · rintro ⟨v, hx, hxv, hy, hyv, hz⟩
    exact ⟨leafCluster T v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hyv⟩,
      fun h => hz (Finset.mem_filter.mp h).2⟩

private theorem triple_partition {V : Type*} [Fintype V] (T : RootedBinTree V)
    {u : V} {t : Triplet V} (hu : ¬ T.IsLeaf u) (ht : TripAt T u t) :
    ∃ a ∈ T.children u, ∃ b ∈ T.children u, a ≠ b ∧
      T.Le t.x a ∧ T.Le t.y a ∧ T.Le t.z b := by
  classical
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, hd, hxu, hyu, hzu, hlca⟩ := ht
  obtain ⟨v, _, hxv, _, hyv, hzv⟩ := (displays_iff T t).mp hd
  have hnv : ¬ T.Le u v := fun h => hzv ⟨hz, le_trans T hzu h⟩
  have hvu : T.Le v u := (ancestors_comparable T hxv hxu).resolve_right hnv
  obtain ⟨a, ha, hva⟩ := descend_child T hvu (fun he => hnv (he ▸ le_refl T u))
  have hxa := le_trans T hxv hva
  have hya := le_trans T hyv hva
  obtain ⟨b, hb, hzb⟩ := descend_child T hzu (fun he => hu (he ▸ hz))
  refine ⟨a, ha, b, hb, ?_, hxa, hya, hzb⟩
  intro he
  have hua := hlca a hxa hya (he ▸ hzb)
  have he' := le_antisymm T (child_le T ha) hua
  have hd := depth_child T ha
  rw [he'] at hd
  omega

private theorem separated_images {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {u a b : G.V} (ha : a ∈ G.tree.children u) (hb : b ∈ G.tree.children u)
    (hab : a ≠ b) (hne : ¬ ∃ c ∈ G.tree.children u, M u = M c) :
    ¬ S.tree.Le (M a) (M b) := by
  classical
  intro h
  have hu := child_internal G.tree ha
  obtain ⟨p, q, hpq, hp⟩ := children_pair G.tree hu
  have hpair : G.tree.children u = {a, b} := by
    have ha' : a = p ∨ a = q := by simpa only [hp, Finset.mem_insert, Finset.mem_singleton] using ha
    have hb' : b = p ∨ b = q := by simpa only [hp, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact False.elim (hab rfl)
    · exact hp
    · simpa only [Finset.pair_comm] using hp
    · exact False.elim (hab rfl)
  have humb : S.tree.Le (M u) (M b) := (hM.2 u hu).2 (M b) (by
    intro c hc
    rcases (by simpa only [hpair, Finset.mem_insert, Finset.mem_singleton] using hc :
      c = a ∨ c = b) with rfl | rfl
    · exact h
    · exact le_refl S.tree _)
  exact hne ⟨b, hb, le_antisymm S.tree humb ((hM.2 u hu).1 b hb)⟩

private theorem inconsistency_implies_child_eq {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) (M : G.V → S.V)
    (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {u : G.V} (hu : ¬ G.tree.IsLeaf u) (ht : IsTripleInconsistent G S u) :
    ∃ c ∈ G.tree.children u, M u = M c := by
  classical
  by_contra hne
  obtain ⟨t, ht, hbad⟩ := ht
  obtain ⟨a, ha, b, hb, hab, hxa, hya, hzb⟩ := triple_partition G.tree hu ht
  have hznot : ¬ S.tree.Le (M t.z) (M a) := by
    intro hza
    rcases ancestors_comparable S.tree hza (map_monotone G S M hM hzb) with h | h
    · exact separated_images G S M hM ha hb hab hne h
    · exact separated_images G S M hM hb ha hab.symm hne h
  apply hbad
  have hx := ht.1
  have hy := ht.2.1
  have hz := ht.2.2.1
  rw [← hM.1 t.x hx, ← hM.1 t.y hy, ← hM.1 t.z hz]
  exact (displays_iff S.tree _).mpr ⟨M a, map_leaf G S M hM hx,
    map_monotone G S M hM hxa, map_leaf G S M hM hy,
    map_monotone G S M hM hya, fun h => hznot h.2⟩

open Classical in
private theorem leaf_in_species_child {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    (c : G.V) {p q : S.V} (hp : p ∈ S.tree.children (M c))
    (hq : q ∈ S.tree.children (M c)) (hpq : p ≠ q)
    (hpair : S.tree.children (M c) = {p, q}) :
    ∃ x, G.tree.IsLeaf x ∧ G.tree.Le x c ∧ S.tree.Le (M x) p := by
  classical
  by_contra hn
  have hall : ∀ x, G.tree.IsLeaf x → G.tree.Le x c → S.tree.Le (M x) q := by
    intro x hx hxc
    have hxne : M x ≠ M c := fun he =>
      child_internal S.tree hp (he ▸ map_leaf G S M hM hx)
    obtain ⟨r, hr, hxr⟩ := descend_child S.tree (map_monotone G S M hM hxc) hxne
    rcases (by simpa only [hpair, Finset.mem_insert, Finset.mem_singleton] using hr :
      r = p ∨ r = q) with rfl | rfl
    · exact False.elim (hn ⟨x, hx, hxc, hxr⟩)
    · exact hxr
  have hmcq := (subtree_lca G S M hM c q).mpr hall
  have he := le_antisymm S.tree (child_le S.tree hq) hmcq
  have hd := depth_child S.tree hq
  rw [he] at hd
  omega

private theorem child_eq_implies_inconsistency {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) (M : G.V → S.V)
    (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    {u : G.V} (hu : ¬ G.tree.IsLeaf u)
    (heq : ∃ c ∈ G.tree.children u, M u = M c) : IsTripleInconsistent G S u := by
  classical
  obtain ⟨c, hc, huc⟩ := heq
  obtain ⟨a, b, hab, hpair⟩ := children_pair G.tree hu
  have hother : ∃ d ∈ G.tree.children u, c ≠ d := by
    rcases (by simpa only [hpair, Finset.mem_insert, Finset.mem_singleton] using hc :
      c = a ∨ c = b) with rfl | rfl
    · exact ⟨b, by simp [hpair], hab⟩
    · exact ⟨a, by simp [hpair], hab.symm⟩
  obtain ⟨d, hd, hcd⟩ := hother
  obtain ⟨z, hz, hzd⟩ := leaf_below G.tree d
  obtain ⟨w, hw, hwc⟩ := leaf_below G.tree c
  have hwz : w ≠ z := fun he => children_disjoint G.tree hc hd hcd (he ▸ hwc) hzd
  have hwmc := map_monotone G S M hM hwc
  have hzmc : S.tree.Le (M z) (M c) := by
    rw [← huc]
    exact map_monotone G S M hM (le_trans G.tree hzd (child_le G.tree hd))
  have hmc : ¬ S.tree.IsLeaf (M c) := by
    intro hl
    have he := (leaf_descendant S.tree hl hwmc).trans (leaf_descendant S.tree hl hzmc).symm
    exact hwz (map_leaf_injective G S M hM hw hz he)
  obtain ⟨p, q, hpq, hpairs⟩ := children_pair S.tree hmc
  have hp : p ∈ S.tree.children (M c) := by simp [hpairs]
  have hq : q ∈ S.tree.children (M c) := by simp [hpairs]
  obtain ⟨x, hx, hxc, hxp⟩ := leaf_in_species_child G S M hM c hp hq hpq hpairs
  obtain ⟨y, hy, hyc, hyq⟩ := leaf_in_species_child G S M hM c hq hp hpq.symm
    (by simpa only [Finset.pair_comm] using hpairs)
  have hxy : x ≠ y := fun he => children_disjoint S.tree hp hq hpq (he ▸ hxp) hyq
  have hxz : x ≠ z := fun he => children_disjoint G.tree hc hd hcd (he ▸ hxc) hzd
  have hyz : y ≠ z := fun he => children_disjoint G.tree hc hd hcd (he ▸ hyc) hzd
  refine ⟨⟨x, y, z⟩, ?_, ?_⟩
  · refine ⟨hx, hy, hz, hxy, hxz, hyz, ?_, le_trans G.tree hxc (child_le G.tree hc),
      le_trans G.tree hyc (child_le G.tree hc), le_trans G.tree hzd (child_le G.tree hd), ?_⟩
    · exact (displays_iff G.tree _).mpr ⟨c, hx, hxc, hy, hyc,
        fun h => children_disjoint G.tree hc hd hcd h.2 hzd⟩
    · intro v hxv _ hzv
      exact above_siblings G.tree hc hd hcd hxc hzd hxv hzv
  · rw [← hM.1 x hx, ← hM.1 y hy, ← hM.1 z hz]
    intro hs
    obtain ⟨v, _, hxv, _, hyv, hzv⟩ := (displays_iff S.tree _).mp hs
    exact hzv ⟨map_leaf G S M hM hz, le_trans S.tree hzmc
      (above_siblings S.tree hp hq hpq hxp hyq hxv hyv)⟩

private theorem internal_equivalences {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (M : G.V → S.V) (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    (u : G.V) (hu : ¬ G.tree.IsLeaf u) :
    (IsDup G.tree S.tree M u ↔ ∃ c ∈ G.tree.children u, M u = M c) ∧
    (IsDup G.tree S.tree M u ↔ IsTripleInconsistent G S u) := by
  have h := lca_child_eq_iff G S M hM hu
  exact ⟨h, h.trans ⟨child_eq_implies_inconsistency G S M hM hu,
    inconsistency_implies_child_eq G S M hM hu⟩⟩

private theorem leaf_not_inconsistent {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    {u : G.V} (hu : G.tree.IsLeaf u) : ¬ IsTripleInconsistent G S u := by
  rintro ⟨t, ht, _⟩
  have hx := leaf_descendant G.tree hu ht.2.2.2.2.2.2.2.1
  have hy := leaf_descendant G.tree hu ht.2.2.2.2.2.2.2.2.1
  exact ht.2.2.2.1 (hx.trans hy.symm)

private theorem cost_equality {X ι : Type*} [Fintype ι] (S : SpeciesTree X)
    (Gs : ι → GeneTree X) (M : (i : ι) → (Gs i).V → S.V)
    (hM : ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i)) :
    duplicationCost Gs S M = tripleInconsistencyCost Gs S := by
  classical
  unfold duplicationCost tripleInconsistencyCost
  apply Finset.sum_congr rfl
  intro i _
  have hiff (u : (Gs i).V) : IsDup (Gs i).tree S.tree (M i) u ↔
      IsTripleInconsistent (Gs i) S u := by
    by_cases hu : (Gs i).tree.IsLeaf u
    · exact iff_of_false (fun h => h.1 hu) (leaf_not_inconsistent (Gs i) S hu)
    · exact (internal_equivalences (Gs i) S (M i) (hM i) u hu).2
  unfold gd dupIndicator
  simp only [hiff]
  simpa only [Finset.sum_const_zero, Finset.sum_ite_irrel, Finset.mem_univ, true_and] using
    (Finset.sum_boole (R := ℤ) (IsTripleInconsistent (Gs i) S) Finset.univ)

/-- **Gene duplications are rooted-triple inconsistencies.** For finite rooted binary
gene and species trees, with injective gene-leaf labellings and the LCA reconciliation,
every internal gene vertex is a duplication exactly when it is triple-inconsistent.
The existing `IsDup` predicate agrees here with equality of the vertex image and a
child image. Consequently the collection's duplication and triple-inconsistent-vertex
costs agree for every species tree, and both problems have precisely the same minimizing
species trees on the fixed taxon set `X`. The finite index type allows repeated gene trees;
injectivity is required only on each gene tree's leaves.

Source: W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca and O. Eulenstein,
"An ILP solution for the gene duplication problem", BMC Bioinformatics 12 (Suppl 1),
S14 (2011), Definitions 1–6, Theorem 1 and Corollary 1,
https://doi.org/10.1186/1471-2105-12-s1-s14. -/
public theorem geneDuplication_iff_tripleInconsistency
    {X ι : Type*} [Fintype ι] (S : SpeciesTree X) (Gs : ι → GeneTree X) :
    (∀ (G : GeneTree X) (M : G.V → S.V),
      IsLCAReconciliation G.tree S.tree (leafMap G S) M →
      ∀ u, ¬ G.tree.IsLeaf u →
        (IsDup G.tree S.tree M u ↔ ∃ c ∈ G.tree.children u, M u = M c) ∧
        (IsDup G.tree S.tree M u ↔ IsTripleInconsistent G S u)) ∧
    (∀ (M : (i : ι) → (Gs i).V → S.V),
      (∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i)) →
      duplicationCost Gs S M = tripleInconsistencyCost Gs S) ∧
    ∀ (M : (i : ι) → (Gs i).V → S.V),
      (∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i)) →
      ((∀ (S' : SpeciesTree X) (M' : (i : ι) → (Gs i).V → S'.V),
        (∀ i, IsLCAReconciliation (Gs i).tree S'.tree (leafMap (Gs i) S') (M' i)) →
        duplicationCost Gs S M ≤ duplicationCost Gs S' M') ↔
      (∀ S' : SpeciesTree X, tripleInconsistencyCost Gs S ≤ tripleInconsistencyCost Gs S'))
    := by
  refine ⟨fun G M hM u hu => internal_equivalences G S M hM u hu,
    fun M hM => cost_equality S Gs M hM, ?_⟩
  intro M hM
  constructor
  · intro h S'
    obtain ⟨M', hM'⟩ := exists_lca_family Gs S'
    rw [← cost_equality S Gs M hM, ← cost_equality S' Gs M' hM']
    exact h S' M' hM'
  · intro h S' M' hM'
    rw [cost_equality S Gs M hM, cost_equality S' Gs M' hM']
    exact h S'


end WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted

