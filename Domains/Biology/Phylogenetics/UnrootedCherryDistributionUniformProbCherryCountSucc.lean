/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CherryDistribution
import all Domains.Biology.ComputationalBiology.CherryDistribution
import all MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

/-!
# The PDA cherry recursion

The uniform cherry probabilities on successive taxon sets satisfy the recursion of
Choi, Thompson and Wu (2020), Theorem 3, Eq. (23). The proof counts insertions of a
new leaf at a marked edge. A pendant edge increases the cherry count exactly when
its leaf belongs to no cherry.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open scoped Nat

open private cherry_iff_cluster classCherryCount classesWith_eq
  from Domains.Biology.ComputationalBiology.CherryDistribution

open private eq_union_or_subset_of_subset_union exists_drawing leafSet clusterFinset
  leafSet_node leafSet_nonempty nodup_disjoint mem_clusterFinset_sub exists_root_nbr
  two_children cluster_mem cluster_label cluster_nonempty cluster_injective exists_child_toward
  beyond_of_child ancestor_unique adj_unique_of_degree_one degree_label label_ne_root
  from MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

private abbrev Hierarchy {α : Type} [DecidableEq α] (S : Finset α) :=
  {H : Finset (Finset α) // IsBinaryHierarchy S H}

private theorem card_clusters {α : Type} [DecidableEq α] (t : PlaneTree α)
    (ht : t.leaves.Nodup) : (clusterFinset t).card = 2 * (leafSet t).card - 1 := by
  induction t with
  | leaf x => simp [clusterFinset, leafSet, PlaneTree.leaves]
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := nodup_disjoint ht
    have hdisj : Disjoint (clusterFinset l) (clusterFinset r) := by
      rw [Finset.disjoint_left]
      intro C hC hC'
      obtain ⟨x, hx⟩ := (mem_clusterFinset_sub l C hC).1
      exact Finset.disjoint_left.mp hd ((mem_clusterFinset_sub l C hC).2 hx)
        ((mem_clusterFinset_sub r C hC').2 hx)
    have hlt := (leafSet_nonempty l).card_pos
    have hrt := (leafSet_nonempty r).card_pos
    have hcard := Finset.card_union_of_disjoint hd
    have htop : leafSet l ∪ leafSet r ∉ clusterFinset l ∪ clusterFinset r := by
      rw [Finset.mem_union]
      rintro (h | h)
      · have := Finset.card_le_card (mem_clusterFinset_sub l _ h).2
        omega
      · have := Finset.card_le_card (mem_clusterFinset_sub r _ h).2
        omega
    simp only [clusterFinset, leafSet_node, Finset.card_insert_of_notMem htop,
      Finset.card_union_of_disjoint hdisj, ihl hl, ihr hr, hcard]
    omega

private theorem card_hierarchy {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) : H.1.card = 2 * S.card - 1 := by
  obtain ⟨t, ht, hH⟩ := exists_drawing _ S H.1 rfl H.2
  have hs : leafSet t = S := by simp [leafSet, ht]
  rw [← hH, card_clusters t (ht ▸ S.nodup), hs]

-- An edge in the tree oriented away from a leaf corresponds to its downstream cluster.
-- Insertion enlarges precisely the old clusters containing the marked cluster.
private def liftCluster {α : Type} [DecidableEq α] (a : α) (C D : Finset α) :
    Finset α :=
  if C ⊆ D then insert a D else D

private def insertLeaf {α : Type} [DecidableEq α] (a : α) (C : Finset α)
    (H : Finset (Finset α)) : Finset (Finset α) :=
  insert {a} (insert C (H.image (liftCluster a C)))

private theorem erase_liftCluster {α : Type} [DecidableEq α] {a : α} {C D : Finset α}
    (ha : a ∉ D) : (liftCluster a C D).erase a = D := by
  by_cases h : C ⊆ D <;> simp [liftCluster, h, ha]

private theorem insertLeaf_valid {α : Type} [DecidableEq α] {a : α} {S C : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) (ha : a ∉ S) (hC : C ∈ H) :
    IsBinaryHierarchy (insert a S) (insertLeaf a C H) := by
  obtain ⟨hS, hsub, hsingle, hlam, hsplit⟩ := hH
  have hCs := (hsub C hC).2
  have hac : a ∉ C := fun h => ha (hCs h)
  have hLift (D) (hD : D ∈ H) : liftCluster a C D ∈ insertLeaf a C H := by
    simp [insertLeaf, Finset.mem_image_of_mem _ hD]
  have hmem (D) : D ∈ insertLeaf a C H ↔
      D = {a} ∨ D = C ∨ ∃ E ∈ H, liftCluster a C E = D := by
    simp [insertLeaf]
  have hnest (D E) (hD : D ⊆ E) : liftCluster a C D ⊆ liftCluster a C E := by
    by_cases hCD : C ⊆ D
    · simpa [liftCluster, hCD, hCD.trans hD] using Finset.insert_subset_insert a hD
    · by_cases hCE : C ⊆ E
      · exact by simpa [liftCluster, hCD, hCE] using hD.trans (Finset.subset_insert a E)
      · simpa [liftCluster, hCD, hCE] using hD
  have hSep (D E) (hD : D ∈ H) (hE : E ∈ H) (hd : Disjoint D E) :
      Disjoint (liftCluster a C D) (liftCluster a C E) := by
    have hD' : a ∉ D := fun h => ha ((hsub D hD).2 h)
    have hE' : a ∉ E := fun h => ha ((hsub E hE).2 h)
    by_cases hCD : C ⊆ D <;> by_cases hCE : C ⊆ E
    · exact ((hsub C hC).1.ne_empty (disjoint_self.mp (hd.mono hCD hCE))).elim
    · simpa [liftCluster, hCD, hCE, hE'] using hd
    · simpa [liftCluster, hCD, hCE, hD'] using hd
    · simpa [liftCluster, hCD, hCE] using hd
  have old_mem (D) (hD : D ∈ H) (hd : ¬ C ⊂ D) : D ∈ insertLeaf a C H := by
    by_cases h : C ⊆ D
    · have : C = D := by
        by_contra hne
        exact hd (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
      simp [insertLeaf, this]
    · simpa [liftCluster, h] using hLift D hD
  have hwithC (D) (hD : D ∈ H) :
      C ⊆ liftCluster a C D ∨ liftCluster a C D ⊆ C ∨ Disjoint C (liftCluster a C D) := by
    rcases hlam C hC D hD with h | h | h
    · exact Or.inl (by simpa [liftCluster, h] using h.trans (Finset.subset_insert a D))
    · by_cases he : C ⊆ D
      · exact Or.inl (by simpa [liftCluster, he] using he.trans (Finset.subset_insert a D))
      · exact Or.inr (Or.inl (by simpa [liftCluster, he] using h))
    · have he : ¬ C ⊆ D := fun he =>
        (hsub C hC).1.ne_empty (disjoint_self.mp (h.mono_right he))
      exact Or.inr (Or.inr (by simpa [liftCluster, he] using h))
  have hwithA (D : Finset α) : {a} ⊆ D ∨ Disjoint {a} D := by
    by_cases h : a ∈ D <;> simp [h]
  refine ⟨by simpa [liftCluster, hCs] using hLift S hS, ?_, ?_, ?_, ?_⟩
  · intro D hD
    rcases (hmem D).mp hD with he | he | ⟨E, hE, he⟩
    · subst D
      exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr (by simp)⟩
    · subst D
      exact ⟨(hsub C hC).1, hCs.trans (Finset.subset_insert a S)⟩
    · subst D
      obtain ⟨he, hs⟩ := hsub E hE
      by_cases h : C ⊆ E
      · rw [liftCluster, ite_eq_left h]
        exact ⟨⟨a, Finset.mem_insert_self _ _⟩, Finset.insert_subset_insert a hs⟩
      · rw [liftCluster, ite_eq_right h]
        exact ⟨he, hs.trans (Finset.subset_insert a S)⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [insertLeaf]
    · apply old_mem _ (hsingle _ hx)
      intro h
      have hlt := Finset.card_lt_card h
      have hpos := (hsub C hC).1.card_pos
      rw [Finset.card_singleton] at hlt
      omega
  · intro D hD E hE
    rcases (hmem D).mp hD with h | h | ⟨D', hD', h⟩
    · subst D
      exact (hwithA E).imp_right Or.inr
    · subst D
      rcases (hmem E).mp hE with h | h | ⟨E', hE', h⟩
      · subst E
        rcases hwithA C with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.symm)
      · subst E
        exact Or.inl le_rfl
      · subst E
        exact hwithC E' hE'
    · subst D
      rcases (hmem E).mp hE with h | h | ⟨E', hE', h⟩
      · subst E
        rcases hwithA (liftCluster a C D') with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.symm)
      · subst E
        rcases hwithC D' hD' with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · subst E
        rcases hlam D' hD' E' hE' with h | h | h
        · exact Or.inl (hnest D' E' h)
        · exact Or.inr (Or.inl (hnest E' D' h))
        · exact Or.inr (Or.inr (hSep D' E' hD' hE' h))
  · have splitOld (D) (hD : D ∈ H) (hd : ¬ C ⊂ D) (hcard : 1 < D.card) :
        ∃ E ∈ insertLeaf a C H, ∃ F ∈ insertLeaf a C H, Disjoint E F ∧ E ∪ F = D := by
      obtain ⟨E, hE, F, hF, hEF, hU⟩ := hsplit D hD hcard
      exact ⟨E, old_mem E hE fun h => hd (h.trans_le (hU ▸ Finset.subset_union_left)),
        F, old_mem F hF fun h => hd (h.trans_le (hU ▸ Finset.subset_union_right)), hEF, hU⟩
    intro Q hQ hcard
    rcases (hmem Q).mp hQ with h | h | ⟨D, hD, h⟩
    · subst Q
      simp at hcard
    · subst Q
      exact splitOld C hC (lt_irrefl _) hcard
    subst Q
    by_cases h : C ⊆ D
    · rw [liftCluster, ite_eq_left h] at hcard ⊢
      by_cases he : D = C
      · subst D
        exact ⟨{a}, by simp [insertLeaf], C, by simp [insertLeaf], by simpa using hac,
          by simp⟩
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm he⟩)
      have hpos := (hsub C hC).1.card_pos
      obtain ⟨E, hE, F, hF, hd, hu⟩ := hsplit D hD (by omega)
      have hcover := eq_union_or_subset_of_subset_union
        (show IsBinaryHierarchy S H from ⟨hS, hsub, hsingle, hlam, hsplit⟩)
        hC hE hF hd (hu ▸ h)
      have hunion : liftCluster a C E ∪ liftCluster a C F = insert a D := by
        rcases hcover with he' | hCE | hCF
        · exact (he (he'.trans hu).symm).elim
        · have hn : ¬ C ⊆ F := fun hCF =>
            (hsub C hC).1.ne_empty (disjoint_self.mp (hd.mono hCE hCF))
          simp [liftCluster, hCE, hn, Finset.insert_union, hu]
        · have hn : ¬ C ⊆ E := fun hCE =>
            (hsub C hC).1.ne_empty (disjoint_self.mp (hd.mono hCE hCF))
          simp [liftCluster, hn, hCF, Finset.union_insert, hu]
      exact ⟨_, hLift E hE, _, hLift F hF, hSep E F hE hF hd, hunion⟩
    · rw [liftCluster, ite_eq_right h] at hcard ⊢
      exact splitOld D hD (fun hd => h hd.le) hcard

private theorem recover_hierarchy {α : Type} [DecidableEq α] {a : α} {S C : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) (ha : a ∉ S) (hC : C ∈ H) :
    ((insertLeaf a C H).image (fun D => D.erase a)).erase ∅ = H := by
  have hn (D) (hD : D ∈ H) : a ∉ D := fun h => ha ((hH.2.1 D hD).2 h)
  ext D
  simp only [insertLeaf, Finset.image_insert, Finset.image_image, Finset.erase_singleton,
    Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨hne, h | h | ⟨E, hE, rfl⟩⟩
    · exact (hne h).elim
    · rw [Finset.erase_eq_of_notMem (hn C hC)] at h
      exact h ▸ hC
    · simpa [erase_liftCluster (hn E hE)] using hE
  · intro hD
    exact ⟨(hH.2.1 D hD).1.ne_empty, Or.inr (Or.inr
      ⟨D, hD, erase_liftCluster (hn D hD)⟩)⟩

private theorem recover_site {α : Type} [DecidableEq α] {a : α} {S C : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) (ha : a ∉ S) (hC : C ∈ H) :
    IsLeast {D | D ∈ insertLeaf a C H ∧ a ∈ D ∧ 1 < D.card} (insert a C) := by
  have hac : a ∉ C := fun h => ha ((hH.2.1 C hC).2 h)
  refine ⟨⟨?_, by simp, ?_⟩, ?_⟩
  · have he : liftCluster a C C = insert a C := by simp [liftCluster]
    rw [← he]
    simp [insertLeaf, Finset.mem_image_of_mem _ hC]
  · simpa [Finset.card_insert_of_notMem hac] using (hH.2.1 C hC).1.card_pos
  · intro D hD
    obtain ⟨hD, haD, hcard⟩ := hD
    simp only [insertLeaf, Finset.mem_insert, Finset.mem_image] at hD
    rcases hD with rfl | rfl | ⟨E, hE, rfl⟩
    · simp at hcard
    · exact (hac haD).elim
    · by_cases h : C ⊆ E
      · simp [liftCluster, h, Finset.insert_subset_insert a h]
      · exact (ha ((hH.2.1 E hE).2 (by simpa [liftCluster, h] using haD))).elim

private abbrev Marked {α : Type} [DecidableEq α] (S : Finset α) :=
  Σ H : Hierarchy S, {C // C ∈ H.1}

private def graft {α : Type} [DecidableEq α] {S : Finset α} {a : α} (ha : a ∉ S) :
    Marked S → Hierarchy (insert a S) :=
  fun p => ⟨insertLeaf a p.2.1 p.1.1, insertLeaf_valid p.1.2 ha p.2.2⟩

private theorem graft_injective {α : Type} [DecidableEq α] {S : Finset α}
    {a : α} (ha : a ∉ S) : Function.Injective (graft ha) := by
  intro p q hpq
  have he := congrArg Subtype.val hpq
  have hH : p.1 = q.1 := Subtype.ext <| by
    rw [← recover_hierarchy p.1.2 ha p.2.2, ← recover_hierarchy q.1.2 ha q.2.2]
    rw [show insertLeaf a p.2.1 p.1.1 = insertLeaf a q.2.1 q.1.1 from he]
  obtain ⟨P, C, hC⟩ := p
  obtain ⟨Q, D, hD⟩ := q
  change P = Q at hH
  subst Q
  have h₁ := recover_site P.2 ha hC
  have h₂ := recover_site P.2 ha hD
  change insertLeaf a C P.1 = insertLeaf a D P.1 at he
  rw [he] at h₁
  have hCD := congrArg (fun E : Finset α => E.erase a) (h₁.unique h₂)
  have hn (E) (hE : E ∈ P.1) : a ∉ E := fun hm => ha ((P.2.2.1 E hE).2 hm)
  change (insert a C).erase a = (insert a D).erase a at hCD
  have : C = D := by simpa [hn C hC, hn D hD] using hCD
  subst D
  rfl

private noncomputable def graftEquiv {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset α} {a : α} (ha : a ∉ S) (hS : S.Nonempty) :
    Marked S ≃ Hierarchy (insert a S) := by
  classical
  refine Equiv.ofBijective (graft ha) ((graft_injective ha).bijective_of_nat_card_le ?_)
  have hs := hS.card_pos
  have hcard : Nat.card (Marked S) = Nat.card (Hierarchy S) * (2 * S.card - 1) := by
    rw [Nat.card_sigma]
    have hf (H : Hierarchy S) : Nat.card {C // C ∈ H.1} = 2 * S.card - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_hierarchy]
    simp_rw [hf]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact congrArg (· * (2 * S.card - 1)) (Nat.card_eq_fintype_card (α := Hierarchy S)).symm
  rw [hcard, nat_card_binaryHierarchy S hS,
    nat_card_binaryHierarchy (insert a S) (by simp), Finset.card_insert_of_notMem ha]
  have he : 2 * (S.card + 1) - 3 = (2 * S.card - 2) + 1 := by omega
  rw [he, Nat.doubleFactorial_add_one, mul_comm]
  have : 2 * S.card - 2 + 1 = 2 * S.card - 1 := by omega
  rw [this]
  exact le_rfl

-- Cherries away from the reference leaf are clusters of size two. A cherry containing
-- the reference leaf is represented by the complementary cluster.
private def small {α : Type} [DecidableEq α] (H : Finset (Finset α)) :=
  H.filter (fun D => D.card = 2)

private def large {α : Type} [DecidableEq α] (S : Finset α) (H : Finset (Finset α)) :=
  H.filter (fun D => D.card + 1 = S.card)

private def score {α : Type} [DecidableEq α] {S : Finset α} (H : Hierarchy S) :=
  (small H.1).card + (large S H.1).card

private theorem rootCherry_iff {α : Type} [Fintype α] [DecidableEq α]
    (T : UnrootedBinaryTree α) {r b : α} (hb : b ≠ r) (hn : 4 ≤ Fintype.card α) :
    (∃ v, T.G.Adj (T.label r : T.V) v ∧ T.G.Adj (T.label b : T.V) v) ↔
      (Finset.univ.erase r).erase b ∈ clusterSet T r := by
  let S := (Finset.univ : Finset α).erase r
  have hS : S.card = Fintype.card α - 1 := by
    simp [S, Finset.card_erase_of_mem]
  have hbS : b ∈ S := by simp [S, hb]
  obtain ⟨v, hv, hvS⟩ := exists_root_nbr T r
  have hvr : v ≠ T.label r := hv.ne.symm
  have hvd : T.G.degree v = 3 := by
    apply T.degree_eq_three
    intro hd
    obtain ⟨x, hx⟩ := T.label.surjective ⟨v, hd⟩
    have he : (T.label x : T.V) = v := congrArg Subtype.val hx
    have hxr : x ≠ r := fun h => hvr (h ▸ he.symm)
    rw [← he, cluster_label T hxr] at hvS
    have hc := congrArg Finset.card hvS
    change _ = S.card at hc
    simp at hc
    omega
  obtain ⟨l, u, hlu, hl, hu, hld, hud, hall⟩ := two_children T.isTree hvd hvr
  let L := cluster T r l
  let R := cluster T r u
  have hlr : l ≠ T.label r := by
    intro h
    rw [h, SimpleGraph.dist_self] at hld
    omega
  have hur : u ≠ T.label r := by
    intro h
    rw [h, SimpleGraph.dist_self] at hud
    omega
  have hL : L ∈ clusterSet T r := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hR : R ∈ clusterSet T r := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hd : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun x hx hy => hlu ?_
    exact ancestor_unique T.isTree _ l u rfl ((cluster_mem T r l x).mp hx).2
      ((cluster_mem T r u x).mp hy).2 (hld.trans hud.symm)
  have hU : L ∪ R = S := by
    change L ∪ R = Finset.univ.erase r
    rw [← hvS]
    ext x
    simp only [Finset.mem_union, L, R, cluster_mem]
    constructor
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, beyond_of_child T.isTree.connected hl hld h⟩
      · exact ⟨hx, beyond_of_child T.isTree.connected hu hud h⟩
    · rintro ⟨hx, h⟩
      have hne : v ≠ T.label x := by
        intro he
        have hdeg := degree_label T x
        rw [← he, hvd] at hdeg
        omega
      obtain ⟨w, hw, hwd, hwb⟩ := exists_child_toward T.isTree.connected h hne
      rcases hall w hw hwd with rfl | rfl
      · exact Or.inl ⟨hx, hwb⟩
      · exact Or.inr ⟨hx, hwb⟩
  have hleft : L = {b} ↔ R = S.erase b := by
    constructor
    · intro he
      have hnot : b ∉ R := Finset.disjoint_left.mp hd (he ▸ Finset.mem_singleton_self b)
      rw [← hU, he]
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      aesop
    · intro he
      rw [he] at hd
      apply Finset.Subset.antisymm
      · intro x hx
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact Finset.disjoint_left.mp hd hx
          (Finset.mem_erase.mpr ⟨hne, hU ▸ Finset.mem_union_left _ hx⟩)
      · apply Finset.singleton_subset_iff.mpr
        rcases Finset.mem_union.mp (hU ▸ hbS) with h | h
        · exact h
        · simp [he] at h
  have hright : R = {b} ↔ L = S.erase b := by
    constructor
    · intro he
      have hnot : b ∉ L := Finset.disjoint_left.mp hd.symm (he ▸ Finset.mem_singleton_self b)
      rw [← hU, he]
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      aesop
    · intro he
      rw [he] at hd
      apply Finset.Subset.antisymm
      · intro x hx
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact Finset.disjoint_left.mp hd.symm hx
          (Finset.mem_erase.mpr ⟨hne, hU ▸ Finset.mem_union_right _ hx⟩)
      · apply Finset.singleton_subset_iff.mpr
        rcases Finset.mem_union.mp (hU ▸ hbS) with h | h
        · simp [he] at h
        · exact h
  change _ ↔ S.erase b ∈ clusterSet T r
  constructor
  · rintro ⟨w, hw, hbw⟩
    have he := adj_unique_of_degree_one (degree_label T r) hw hv
    subst w
    have hvdist := SimpleGraph.dist_eq_one_iff_adj.mpr hv
    have hbpos := T.isTree.connected.pos_dist_of_ne (label_ne_root T hb).symm
    have hbd : T.G.dist (T.label r) (T.label b) = T.G.dist (T.label r) v + 1 := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label r : T.V) hbw with h | h
      · exact h
      · omega
    rcases hall _ hbw.symm hbd with h | h
    · rwa [← hleft.mp (by simp [L, ← h, cluster_label T hb])]
    · rwa [← hright.mp (by simp [R, ← h, cluster_label T hb])]
  · intro h
    have hc := Finset.card_erase_of_mem hbS
    have hLsub : L ⊆ S := hU ▸ Finset.subset_union_left
    have hRsub : R ⊆ S := hU ▸ Finset.subset_union_right
    have hLlt := Finset.card_lt_card (show L ⊂ S from
      Finset.ssubset_iff_subset_ne.mpr ⟨hLsub, fun he =>
        (cluster_nonempty T r hur).ne_empty (disjoint_self.mp
          (hd.mono_left (he ▸ hRsub)))⟩)
    have hRlt := Finset.card_lt_card (show R ⊂ S from
      Finset.ssubset_iff_subset_ne.mpr ⟨hRsub, fun he =>
        (cluster_nonempty T r hlr).ne_empty (disjoint_self.mp
          (hd.mono_right (he ▸ hLsub)))⟩)
    rcases eq_union_or_subset_of_subset_union (isBinaryHierarchy_clusterSet T r)
        h hL hR hd (hU ▸ Finset.erase_subset b S) with he | hle | hle
    · rw [hU] at he
      exact (Finset.notMem_erase b S (he.symm ▸ hbS)).elim
    · have he : S.erase b = L := Finset.eq_of_subset_of_card_le hle (by omega)
      have he' : u = T.label b := cluster_injective T r hur (label_ne_root T hb)
        ((hright.mpr he.symm).trans (cluster_label T hb).symm)
      exact ⟨v, hv, he' ▸ hu.symm⟩
    · have he : S.erase b = R := Finset.eq_of_subset_of_card_le hle (by omega)
      have he' : l = T.label b := cluster_injective T r hlr (label_ne_root T hb)
        ((hleft.mpr he.symm).trans (cluster_label T hb).symm)
      exact ⟨v, hv, he' ▸ hl.symm⟩

private theorem large_complement {α : Type} [DecidableEq α] {S D : Finset α}
    (hsub : D ⊆ S) (hcard : D.card + 1 = S.card) :
    ∃ x ∈ S, D = S.erase x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
    (show (S \ D).card = 1 by rw [Finset.card_sdiff_of_subset hsub]; omega)
  have hx' : x ∈ S \ D := hx ▸ Finset.mem_singleton_self x
  have hxs := (Finset.mem_sdiff.mp hx').1
  have hxd := (Finset.mem_sdiff.mp hx').2
  refine ⟨x, hxs, Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_⟩
  · exact Finset.mem_erase.mpr ⟨fun he => hxd (he ▸ hy), hsub hy⟩
  · rw [Finset.card_erase_of_mem hxs]
    omega

private theorem cherryCount_clusters {α : Type} [Fintype α] [DecidableEq α]
    (T : UnrootedBinaryTree α) (r : α) (hn : 4 ≤ Fintype.card α) :
    cherryCount T = score ⟨clusterSet T r, isBinaryHierarchy_clusterSet T r⟩ := by
  classical
  let S := (Finset.univ : Finset α).erase r
  let H := clusterSet T r
  let f (D : Finset α) := insert r (S \ D)
  have hH : IsBinaryHierarchy S H := isBinaryHierarchy_clusterSet T r
  have hr : r ∉ S := by simp [S]
  have hf : Set.InjOn f (large S H : Set (Finset α)) := by
    intro D hD E hE he
    have hd := (hH.2.1 D (Finset.mem_filter.mp hD).1).2
    have he' := (hH.2.1 E (Finset.mem_filter.mp hE).1).2
    have hEq := congrArg (fun A : Finset α => A.erase r) he
    change (insert r (S \ D)).erase r = (insert r (S \ E)).erase r at hEq
    have hEq' : S \ D = S \ E := by simpa [hr] using hEq
    ext x
    have hx := Finset.ext_iff.mp hEq' x
    simp only [Finset.mem_sdiff] at hx
    by_cases hxs : x ∈ S
    · exact not_iff_not.mp (by simpa [hxs] using hx)
    · exact iff_of_false (fun h => hxs (hd h)) (fun h => hxs (he' h))
  have hdisj : Disjoint (small H) ((large S H).image f) := by
    refine Finset.disjoint_left.mpr fun D hd he => hr ?_
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp he
    exact (hH.2.1 _ (Finset.mem_filter.mp hd).1).2 (by simp [f])
  have hmem (D : Finset α) :
      (D.card = 2 ∧ ∃ v : T.V, ∀ x ∈ D, T.G.Adj (T.label x : T.V) v) ↔
        D ∈ small H ∪ (large S H).image f := by
    have hpair (x y : α) (v : T.V) :
        (∀ z ∈ ({x, y} : Finset α), T.G.Adj (T.label z : T.V) v) ↔
          T.G.Adj (T.label x : T.V) v ∧ T.G.Adj (T.label y : T.V) v := by
      simp
    have hroot (b : α) (hbr : b ≠ r) :
        ({r, b} : Finset α) ∈ (large S H).image f ↔ S.erase b ∈ H := by
      have hb : b ∈ S := by simp [S, hbr]
      have hc (x : α) (hx : x ∈ S) : f (S.erase x) = {r, x} := by
        ext y
        simp only [f, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        aesop
      constructor
      · intro h
        obtain ⟨D, hD, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨hDH, hcard⟩ := Finset.mem_filter.mp hD
        obtain ⟨x, hx, rfl⟩ := large_complement (hH.2.1 D hDH).2 hcard
        rw [hc x hx] at hEq
        have hx' : x ≠ r := fun h => hr (h ▸ hx)
        have he : x = b := by
          have hm : x ∈ ({r, b} : Finset α) := hEq ▸ (by simp)
          simpa [hx'] using hm
        exact he ▸ hDH
      · intro h
        exact Finset.mem_image.mpr ⟨S.erase b, Finset.mem_filter.mpr
          ⟨h, by rw [Finset.card_erase_of_mem hb]; have := S.card_pos.mpr ⟨b, hb⟩; omega⟩,
          hc b hb⟩
    constructor
    · rintro ⟨hcard, hch⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨v, hv⟩ := hch
      obtain ⟨hx, hy⟩ := (hpair x y v).mp hv
      by_cases hxr : x = r
      · subst x
        exact Finset.mem_union_right _ ((hroot y hxy.symm).mpr
          ((rootCherry_iff T hxy.symm hn).mp ⟨v, hx, hy⟩))
      by_cases hyr : y = r
      · subst y
        rw [Finset.pair_comm]
        exact Finset.mem_union_right _ ((hroot x hxr).mpr
          ((rootCherry_iff T hxr hn).mp ⟨v, hy, hx⟩))
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨(cherry_iff_cluster T r x y hxr hyr hxy hn).mp ⟨v, hx, hy⟩, hcard⟩)
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨hD, hc⟩ := Finset.mem_filter.mp h
        refine ⟨hc, ?_⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
        have hx : x ≠ r := fun he => hr (he ▸ (hH.2.1 _ hD).2 (by simp))
        have hy : y ≠ r := fun he => hr (he ▸ (hH.2.1 _ hD).2 (by simp))
        obtain ⟨v, hv⟩ := (cherry_iff_cluster T r x y hx hy hxy hn).mpr hD
        exact ⟨v, (hpair x y v).mpr hv⟩
      · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hEH, hc⟩ := Finset.mem_filter.mp hE
        obtain ⟨b, hb, rfl⟩ := large_complement (hH.2.1 E hEH).2 hc
        have hbr : b ≠ r := fun he => hr (he ▸ hb)
        have hEq : f (S.erase b) = {r, b} := by
          ext x
          simp only [f, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          aesop
        rw [hEq]
        obtain ⟨v, hv⟩ := (rootCherry_iff T hbr hn).mpr hEH
        exact ⟨Finset.card_pair hbr.symm, v, (hpair r b v).mpr hv⟩
  change Nat.card {D : Finset α // _} = (small H).card + (large S H).card
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf]

private theorem large_unique {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) (hs : 3 ≤ S.card) {D E} (hD : D ∈ large S H.1)
    (hE : E ∈ large S H.1) : D = E := by
  obtain ⟨hd, hdc⟩ := Finset.mem_filter.mp hD
  obtain ⟨he, hec⟩ := Finset.mem_filter.mp hE
  rcases H.2.2.2.2.1 D hd E he with h | h | h
  · exact Finset.eq_of_subset_of_card_le h (by omega)
  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
  · have hc := Finset.card_union_of_disjoint h
    have hle := Finset.card_le_card (Finset.union_subset
      (H.2.2.1 D hd).2 (H.2.2.1 E he).2)
    omega

private theorem small_disjoint {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) {D E} (hD : D ∈ small H.1) (hE : E ∈ small H.1)
    (hne : D ≠ E) : Disjoint D E := by
  obtain ⟨hd, hdc⟩ := Finset.mem_filter.mp hD
  obtain ⟨he, hec⟩ := Finset.mem_filter.mp hE
  rcases H.2.2.2.2.1 D hd E he with h | h | h
  · exact (hne (Finset.eq_of_subset_of_card_le h (by omega))).elim
  · exact (hne (Finset.eq_of_subset_of_card_le h (by omega)).symm).elim
  · exact h

private theorem large_excludes {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) {D C : Finset α} (hD : D ∈ large S H.1) (hC : C ∈ H.1)
    (hx : ∃ x ∈ S, D = S.erase x) :
    ¬ C ⊆ D ↔ C = S ∨ C = S \ D := by
  obtain ⟨hd, hdc⟩ := Finset.mem_filter.mp hD
  have hDs := (H.2.2.1 D hd).2
  have hCs := (H.2.2.1 C hC).2
  obtain ⟨x, hx, rfl⟩ := hx
  have hdiff : S \ S.erase x = {x} := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    aesop
  rw [hdiff]
  constructor
  · intro h
    rcases H.2.2.2.2.1 C hC (S.erase x) hd with he | he | he
    · exact (h he).elim
    · left
      apply Finset.eq_of_subset_of_card_le hCs
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨he, fun hn => h hn.ge⟩)
      omega
    · right
      have hsub : C ⊆ {x} := by
        intro y hy
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact Finset.disjoint_left.mp he hy (Finset.mem_erase.mpr ⟨hne, hCs hy⟩)
      obtain ⟨y, hy⟩ := (H.2.2.1 C hC).1
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr
        (Finset.mem_singleton.mp (hsub hy) ▸ hy))
  · rintro (he | he) h
    · exact Finset.notMem_erase x S (h (he.symm ▸ hx))
    · exact Finset.notMem_erase x S (h (he.symm ▸ Finset.mem_singleton_self x))

-- The pendant sites are the singletons and the top cluster. The top cluster represents
-- the edge incident to the reference leaf.
private def pendant {α : Type} [DecidableEq α] (S : Finset α) : Finset (Finset α) :=
  insert S (S.image fun x => {x})

private def pairedSmall {α : Type} [DecidableEq α] (H : Finset (Finset α)) :
    Finset (Finset α) :=
  (small H).biUnion (fun D => D.image fun x => {x})

private def pairedLarge {α : Type} [DecidableEq α] (S : Finset α) (H : Finset (Finset α)) :
    Finset (Finset α) :=
  (large S H).biUnion (fun D => {S, S \ D})

private def paired {α : Type} [DecidableEq α] (S : Finset α) (H : Finset (Finset α)) :=
  pairedSmall H ∪ pairedLarge S H

private theorem pairedSmall_iff {α : Type} [DecidableEq α] {S C : Finset α}
    (H : Hierarchy S) (hC : C ∈ H.1) :
    C ∈ pairedSmall H.1 ↔ ∃ D ∈ small H.1, C ⊂ D := by
  simp only [pairedSmall, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨D, hD, x, hx, rfl⟩
    refine ⟨D, hD, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩⟩
    intro he
    have hd := (Finset.mem_filter.mp hD).2
    simp [← he] at hd
  · rintro ⟨D, hD, hlt⟩
    have hd := (Finset.mem_filter.mp hD).2
    have hlt' := Finset.card_lt_card hlt
    have hp := (H.2.2.1 C hC).1.card_pos
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    exact ⟨D, hD, x, hlt.le (Finset.mem_singleton_self x), rfl⟩

private theorem pairedLarge_iff {α : Type} [DecidableEq α] {S C : Finset α}
    (H : Hierarchy S) (hC : C ∈ H.1) :
    C ∈ pairedLarge S H.1 ↔ ∃ D ∈ large S H.1, ¬ C ⊆ D := by
  simp only [pairedLarge, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  apply exists_congr
  intro D
  apply and_congr_right
  intro hd
  exact (large_excludes H hd hC (large_complement
    (H.2.2.1 D (Finset.mem_filter.mp hd).1).2 (Finset.mem_filter.mp hd).2)).symm

private theorem paired_disjoint {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) (hs : 3 ≤ S.card) :
    Disjoint (pairedSmall H.1) (pairedLarge S H.1) := by
  refine Finset.disjoint_left.mpr ?_
  intro C hc he
  obtain ⟨D, hd, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨E, he, he'⟩ := Finset.mem_biUnion.mp he
  have hd' := (Finset.mem_filter.mp hd).1
  have heH := (Finset.mem_filter.mp he).1
  obtain ⟨y, hy, hyE⟩ := large_complement (H.2.2.1 E heH).2 (Finset.mem_filter.mp he).2
  have hdiff : S \ E = {y} := by
    rw [hyE]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    aesop
  rw [hdiff] at he'
  rcases Finset.mem_insert.mp he' with h | h
  · have hcard := congrArg Finset.card h
    simp at hcard
    omega
  · have hxy : x = y := by simpa using h
    subst y
    have hnx : ¬ D ⊆ E := fun hn => Finset.notMem_erase x S (hyE ▸ hn hx)
    rcases (large_excludes H he hd' ⟨x, hy, hyE⟩).mp hnx with hEq | hEq
    · have := (Finset.mem_filter.mp hd).2
      rw [hEq] at this
      omega
    · have := (Finset.mem_filter.mp hd).2
      rw [hEq, hdiff] at this
      simp at this

private theorem paired_subset_pendant {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) : paired S H.1 ⊆ pendant S := by
  intro C hC
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨D, hd, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      ((H.2.2.1 D (Finset.mem_filter.mp hd).1).2 hx))
  · obtain ⟨D, hd, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, hx, rfl⟩ := large_complement
      (H.2.2.1 D (Finset.mem_filter.mp hd).1).2 (Finset.mem_filter.mp hd).2
    have hdiff : S \ S.erase x = {x} := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      aesop
    rw [hdiff] at h
    rcases Finset.mem_insert.mp h with rfl | h
    · simp [pendant]
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)

private theorem card_paired {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) (hs : 3 ≤ S.card) : (paired S H.1).card = 2 * score H := by
  have hc₁ : (pairedSmall H.1).card = 2 * (small H.1).card := by
    rw [pairedSmall, Finset.card_biUnion]
    · calc
        _ = ∑ D ∈ small H.1, 2 := by
          apply Finset.sum_congr rfl
          intro D hd
          rw [Finset.card_image_of_injOn (fun _ _ _ _ h => Finset.singleton_injective h)]
          exact (Finset.mem_filter.mp hd).2
        _ = _ := by simp [mul_comm]
    · intro D hD E hE hne
      refine Finset.disjoint_left.mpr fun C hC hC' => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hC'
      exact Finset.disjoint_left.mp (small_disjoint H hD hE hne) hx
        (Finset.singleton_injective he ▸ hy)
  have hc₂ : (pairedLarge S H.1).card = 2 * (large S H.1).card := by
    rw [pairedLarge, Finset.card_biUnion]
    · calc
        _ = ∑ D ∈ large S H.1, 2 := by
          apply Finset.sum_congr rfl
          intro D hd
          have hsub := (H.2.2.1 D (Finset.mem_filter.mp hd).1).2
          have hcard := (Finset.mem_filter.mp hd).2
          have hdif : (S \ D).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub]
            omega
          exact Finset.card_pair (fun he => by rw [← he] at hdif; omega)
        _ = _ := by simp [mul_comm]
    · exact fun D hD E hE hne => (hne (large_unique H hs hD hE)).elim
  rw [paired, Finset.card_union_of_disjoint (paired_disjoint H hs), hc₁, hc₂, score]
  omega

private theorem graft_filter_card {α : Type} [DecidableEq α] {S C : Finset α} {a : α}
    (H : Hierarchy S) (ha : a ∉ S) (hC : C ∈ H.1) (p : Finset α → Prop)
    [DecidablePred p] (hp : ¬ p {a}) :
    ((insertLeaf a C H.1).filter p).card =
      (H.1.filter fun D => p (liftCluster a C D)).card + if p C then 1 else 0 := by
  have hn (D) (hD : D ∈ H.1) : a ∉ D := fun h => ha ((H.2.2.1 D hD).2 h)
  have hnot : C ∉ H.1.image (liftCluster a C) := by
    intro h
    obtain ⟨D, hd, he⟩ := Finset.mem_image.mp h
    have hEq := congrArg (fun E : Finset α => E.erase a) he
    rw [erase_liftCluster (hn D hd), Finset.erase_eq_of_notMem (hn C hC)] at hEq
    subst D
    simpa [liftCluster, hn C hC] using congrArg (fun E : Finset α => a ∈ E) he
  have hinj : Set.InjOn (liftCluster a C)
      (↑(H.1.filter fun D => p (liftCluster a C D)) : Set (Finset α)) := by
    intro D hD E hE he
    have h := congrArg (fun F : Finset α => F.erase a) he
    rw [erase_liftCluster (hn D (Finset.mem_filter.mp hD).1),
      erase_liftCluster (hn E (Finset.mem_filter.mp hE).1)] at h
    exact h
  rw [insertLeaf, Finset.filter_insert, ite_eq_right hp, Finset.filter_insert]
  have himage :
      ((H.1.image (liftCluster a C)).filter p).card =
      (H.1.filter fun D => p (liftCluster a C D)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injOn hinj]
  have hfiltered : C ∉ (H.1.image (liftCluster a C)).filter p :=
    fun h => hnot (Finset.mem_filter.mp h).1
  by_cases h : p C
  · rw [ite_eq_left h, Finset.card_insert_of_notMem hfiltered, himage, ite_eq_left h]
  · rw [ite_eq_right h, himage, ite_eq_right h, Nat.add_zero]

-- Track the clusters of each of the two relevant sizes through insertion.
private theorem graft_score {α : Type} [DecidableEq α] {S C : Finset α} {a : α}
    (H : Hierarchy S) (ha : a ∉ S) (hC : C ∈ H.1) (hs : 3 ≤ S.card) :
    score (graft ha ⟨H, C, hC⟩) =
      score H + if C ∈ pendant S \ paired S H.1 then 1 else 0 := by
  have hn (D) (hD : D ∈ H.1) : a ∉ D := fun h => ha ((H.2.2.1 D hD).2 h)
  have hlift (D) (hD : D ∈ H.1) :
      (liftCluster a C D).card = D.card + if C ⊆ D then 1 else 0 := by
    by_cases hh : C ⊆ D <;> simp [liftCluster, hh, Finset.card_insert_of_notMem (hn D hD)]
  have hsm : (H.1.filter fun D => (liftCluster a C D).card = 2) =
      (small H.1).filter (fun D => ¬ C ⊆ D) ∪
        (H.1.filter fun D => D = C ∧ C.card = 1) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_union, small]
    by_cases hD : D ∈ H.1
    · have hpos := (H.2.2.1 C hC).1.card_pos
      rw [hlift D hD]
      simp only [hD, true_and]
      by_cases hsub : C ⊆ D
      · have hle := Finset.card_le_card hsub
        simp only [hsub, ite_true, not_true_eq_false, and_false, false_or]
        constructor
        · intro h
          exact ⟨(Finset.eq_of_subset_of_card_le hsub (by omega)).symm, by omega⟩
        · rintro ⟨rfl, h⟩
          omega
      · have he : D ≠ C := fun h => hsub h.ge
        simp [hsub, he]
    · simp [hD]
  have hdisj : Disjoint ((small H.1).filter (fun D => ¬ C ⊆ D))
      (H.1.filter fun D => D = C ∧ C.card = 1) := by
    refine Finset.disjoint_left.mpr fun D hd he => ?_
    have hd' := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    obtain ⟨_, rfl, he⟩ := Finset.mem_filter.mp he
    omega
  have hself : (H.1.filter fun D => D = C ∧ C.card = 1).card =
      if C.card = 1 then 1 else 0 := by
    by_cases hc : C.card = 1
    · have he : (H.1.filter fun D => D = C ∧ C.card = 1) = {C} := by
        ext D
        simp only [Finset.mem_filter, hc, and_true, Finset.mem_singleton]
        exact ⟨And.right, fun h => ⟨h ▸ hC, h⟩⟩
      rw [he]
      simp [hc]
    · simp [hc]
  have hlg' : (H.1.filter fun D => (liftCluster a C D).card + 1 = (insert a S).card) =
      (large S H.1).filter (C ⊆ ·) := by
    ext D
    simp only [Finset.mem_filter, large]
    by_cases hD : D ∈ H.1
    · rw [hlift D hD, Finset.card_insert_of_notMem ha]
      simp only [hD, true_and]
      by_cases hc : C ⊆ D
      · simp [hc]
      · have he : D ≠ S := fun h => hc (h ▸ (H.2.2.1 C hC).2)
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨(H.2.2.1 D hD).2, he⟩)
        simp [hc]
        omega
    · simp [hD]
  have htop : C.card + 1 = (insert a S).card ↔ C = S := by
    rw [Finset.card_insert_of_notMem ha, Nat.add_right_cancel_iff]
    exact ⟨fun h => Finset.eq_of_subset_of_card_le (H.2.2.1 C hC).2 h.ge,
      fun h => congrArg Finset.card h⟩
  have h₂ : (small (insertLeaf a C H.1)).card =
      ((small H.1).filter fun D => ¬ C ⊆ D).card +
      (if C.card = 1 then 1 else 0) + (if C.card = 2 then 1 else 0) := by
    change ((insertLeaf a C H.1).filter (fun D => D.card = 2)).card = _
    rw [graft_filter_card H ha hC _ (by simp), hsm, Finset.card_union_of_disjoint hdisj, hself]
  have h₃ : (large (insert a S) (insertLeaf a C H.1)).card =
      ((large S H.1).filter (C ⊆ ·)).card + (if C = S then 1 else 0) := by
    change ((insertLeaf a C H.1).filter (fun D => D.card + 1 = (insert a S).card)).card = _
    have hsingle : ¬ ({a} : Finset α).card + 1 = (insert a S).card := by
      simp [Finset.card_insert_of_notMem ha]
      omega
    rw [graft_filter_card H ha hC _ hsingle, hlg']
    by_cases h : C = S
    · rw [ite_eq_left h, ite_eq_left (htop.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (htop.mp hc))]
  have hsplit : (small H.1).filter (fun D => C ⊆ D) =
      (small H.1).filter (fun D => C ⊂ D) ∪
        (H.1.filter fun D => D = C ∧ C.card = 2) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_union, small]
    by_cases he : D = C
    · subst D
      simp [hC]
    · simp [Finset.ssubset_iff_subset_ne, he, Ne.symm he]
  have hsdisj : Disjoint ((small H.1).filter (fun D => C ⊂ D))
      (H.1.filter fun D => D = C ∧ C.card = 2) := by
    refine Finset.disjoint_left.mpr fun D hd he => ?_
    obtain ⟨_, rfl, _⟩ := Finset.mem_filter.mp he
    exact lt_irrefl _ (Finset.mem_filter.mp hd).2
  have hself₂ : (H.1.filter fun D => D = C ∧ C.card = 2).card =
      if C.card = 2 then 1 else 0 := by
    by_cases hc : C.card = 2
    · have he : (H.1.filter fun D => D = C ∧ C.card = 2) = {C} := by
        ext D
        simp only [Finset.mem_filter, hc, and_true, Finset.mem_singleton]
        exact ⟨And.right, fun h => ⟨h ▸ hC, h⟩⟩
      rw [he]
      simp [hc]
    · simp [hc]
  have hsc := Finset.card_filter_add_card_filter_not (s := small H.1) (p := fun D => C ⊆ D)
  rw [hsplit, Finset.card_union_of_disjoint hsdisj, hself₂] at hsc
  have hlc := Finset.card_filter_add_card_filter_not (s := large S H.1) (p := fun D => C ⊆ D)
  have hsm_loss : ((small H.1).filter fun D => C ⊂ D).card =
      if C ∈ pairedSmall H.1 then 1 else 0 := by
    have hiff : ((small H.1).filter fun D => C ⊂ D).Nonempty ↔ C ∈ pairedSmall H.1 := by
      rw [pairedSmall_iff H hC]
      simp [Finset.Nonempty]
    by_cases hc : C ∈ pairedSmall H.1
    · obtain ⟨D, hd⟩ := hiff.mpr hc
      have he : (small H.1).filter (fun D => C ⊂ D) = {D} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hd, fun E he => ?_⟩
        by_contra hne
        obtain ⟨x, hx⟩ := (H.2.2.1 C hC).1
        exact Finset.disjoint_left.mp
          (small_disjoint H (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hd).1 hne)
          ((Finset.mem_filter.mp he).2.le hx) ((Finset.mem_filter.mp hd).2.le hx)
      simp [he, hc]
    · have he := Finset.not_nonempty_iff_eq_empty.mp (fun h => hc (hiff.mp h))
      simp [he, hc]
  have hlg_loss : ((large S H.1).filter fun D => ¬ C ⊆ D).card =
      if C ∈ pairedLarge S H.1 then 1 else 0 := by
    have hiff : ((large S H.1).filter fun D => ¬ C ⊆ D).Nonempty ↔
        C ∈ pairedLarge S H.1 := by
      rw [pairedLarge_iff H hC]
      simp [Finset.Nonempty]
    by_cases hc : C ∈ pairedLarge S H.1
    · obtain ⟨D, hd⟩ := hiff.mpr hc
      have he : (large S H.1).filter (fun D => ¬ C ⊆ D) = {D} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hd, fun E he =>
          large_unique H hs (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hd).1⟩
      simp [he, hc]
    · have he := Finset.not_nonempty_iff_eq_empty.mp (fun h => hc (hiff.mp h))
      simp [he, hc]
  rw [hsm_loss] at hsc
  rw [hlg_loss] at hlc
  have hpend : C ∈ pendant S ↔ C = S ∨ C.card = 1 := by
    simp only [pendant, Finset.mem_insert, Finset.mem_image]
    apply or_congr_right
    constructor
    · rintro ⟨x, _, rfl⟩
      simp
    · intro hc
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨x, (H.2.2.1 _ hC).2 (Finset.mem_singleton_self x), rfl⟩
  have hgain : (if C.card = 1 then 1 else 0) + (if C = S then 1 else 0) =
      (if C ∈ pendant S then 1 else 0 : ℕ) := by
    by_cases ht : C = S
    · have hno : C.card ≠ 1 := by rw [ht]; omega
      rw [ite_eq_right hno, ite_eq_left ht, ite_eq_left (hpend.mpr (Or.inl ht))]
    · by_cases hc : C.card = 1
      · rw [ite_eq_left hc, ite_eq_right ht, ite_eq_left (hpend.mpr (Or.inr hc))]
      · rw [ite_eq_right hc, ite_eq_right ht, ite_eq_right (fun h => (hpend.mp h).elim ht hc)]
  have hloss : (if C ∈ pairedSmall H.1 then 1 else 0) +
      (if C ∈ pairedLarge S H.1 then 1 else 0) =
        (if C ∈ paired S H.1 then 1 else 0 : ℕ) := by
    by_cases hm : C ∈ pairedSmall H.1
    · have hn : C ∉ pairedLarge S H.1 := Finset.disjoint_left.mp (paired_disjoint H hs) hm
      simp [paired, hm, hn]
    · by_cases hn : C ∈ pairedLarge S H.1 <;> simp [paired, hm, hn]
  have hnet : (if C ∈ pendant S then 1 else 0) =
      (if C ∈ paired S H.1 then 1 else 0) +
        (if C ∈ pendant S \ paired S H.1 then 1 else 0 : ℕ) := by
    by_cases h : C ∈ paired S H.1
    · have hp := paired_subset_pendant H h
      simp [h, hp]
    · simp [h]
  change (small (insertLeaf a C H.1)).card + (large (insert a S) (insertLeaf a C H.1)).card = _
  rw [h₂, h₃, score]
  omega

private def increasingSites {α : Type} [DecidableEq α] {S : Finset α} (H : Hierarchy S) :=
  pendant S \ paired S H.1

private theorem increasingSites_subset {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) : increasingSites H ⊆ H.1 := by
  intro C hc
  rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hc).1 with rfl | h
  · exact H.2.1
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact H.2.2.2.1 x hx

private theorem card_pendant {α : Type} [DecidableEq α] {S : Finset α}
    (hs : 3 ≤ S.card) : (pendant S).card = S.card + 1 := by
  have hn : S ∉ S.image (fun x => {x}) := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have := congrArg Finset.card hx
    simp at this
    omega
  rw [pendant, Finset.card_insert_of_notMem hn,
    Finset.card_image_of_injOn (fun _ _ _ _ h => Finset.singleton_injective h)]

private theorem card_increasingSites {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) (hs : 3 ≤ S.card) :
    (increasingSites H).card = S.card + 1 - 2 * score H := by
  rw [increasingSites, Finset.card_sdiff_of_subset (paired_subset_pendant H),
    card_pendant hs, card_paired H hs]

private theorem score_bound {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) (hs : 3 ≤ S.card) : 2 * score H ≤ S.card + 1 := by
  rw [← card_paired H hs, ← card_pendant hs]
  exact Finset.card_le_card (paired_subset_pendant H)

private theorem card_otherSites {α : Type} [DecidableEq α] {S : Finset α}
    (H : Hierarchy S) (hs : 3 ≤ S.card) :
    (H.1 \ increasingSites H).card = S.card - 2 + 2 * score H := by
  rw [Finset.card_sdiff_of_subset (increasingSites_subset H), card_hierarchy,
    card_increasingSites H hs]
  have := score_bound H hs
  omega

private abbrev Fiber {α : Type} [DecidableEq α] (S : Finset α) (k : ℕ) :=
  {H : Hierarchy S // score H = k}

private noncomputable def markedFiberEquiv {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset α} {a : α} (ha : a ∉ S) (hs : 3 ≤ S.card) (k : ℕ) (hk : 0 < k) :
    Fiber (insert a S) k ≃
      (Σ H : Fiber S k, {C // C ∈ H.1.1 \ increasingSites H.1}) ⊕
        (Σ H : Fiber S (k - 1), {C // C ∈ increasingSites H.1}) := by
  classical
  let e := graftEquiv ha (Finset.card_pos.mp (by omega : 0 < S.card))
  have he (p : Marked S) :
      score (e p) = score p.1 + if p.2.1 ∈ increasingSites p.1 then 1 else 0 :=
    graft_score p.1 ha p.2.2 hs
  refine (e.symm.subtypeEquiv (q := fun p => score (e p) = k) (fun q => ?_)).trans ?_
  · simp
  refine
    { toFun := fun p => ?_
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨⟨H, C, hC⟩, hp⟩ := p
    have h := he ⟨H, C, hC⟩
    change score (e ⟨H, C, hC⟩) = k at hp
    by_cases hc : C ∈ increasingSites H
    · exact Sum.inr ⟨⟨H, by simp [hc] at h; omega⟩, C, hc⟩
    · exact Sum.inl ⟨⟨H, by simpa [hc, hp] using h.symm⟩,
        C, Finset.mem_sdiff.mpr ⟨hC, hc⟩⟩
  · rcases x with ⟨⟨H, hH⟩, C, hC⟩ | ⟨⟨H, hH⟩, C, hC⟩
    · obtain ⟨hCH, hc⟩ := Finset.mem_sdiff.mp hC
      exact ⟨⟨H, C, hCH⟩, by simpa [hc, hH] using he ⟨H, C, hCH⟩⟩
    · have hCH := increasingSites_subset H hC
      refine ⟨⟨H, C, hCH⟩, ?_⟩
      have h := he ⟨H, C, hCH⟩
      simp [hC, hH] at h
      omega
  · rintro ⟨⟨H, C, hC⟩, hp⟩
    by_cases hc : C ∈ increasingSites H <;> simp [hc]
  · rintro (⟨⟨H, hH⟩, C, hC⟩ | ⟨⟨H, hH⟩, C, hC⟩)
    · simp [(Finset.mem_sdiff.mp hC).2]
    · simp [hC]

private theorem card_fiber_succ {α : Type} [Finite α] [DecidableEq α]
    {S : Finset α} {a : α} (ha : a ∉ S) (hs : 3 ≤ S.card) (k : ℕ) (hk : 0 < k) :
    Nat.card (Fiber (insert a S) k) =
      (S.card - 2 + 2 * k) * Nat.card (Fiber S k) +
        (S.card + 1 - 2 * (k - 1)) * Nat.card (Fiber S (k - 1)) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  rw [Nat.card_congr (markedFiberEquiv ha hs k hk), Nat.card_sum, Nat.card_sigma, Nat.card_sigma]
  have h₁ (H : Fiber S k) : Nat.card {C // C ∈ H.1.1 \ increasingSites H.1} =
      S.card - 2 + 2 * k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_otherSites H.1 hs, H.2]
  have h₂ (H : Fiber S (k - 1)) : Nat.card {C // C ∈ increasingSites H.1} =
      S.card + 1 - 2 * (k - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_increasingSites H.1 hs, H.2]
  simp_rw [h₁, h₂]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  change Fintype.card (Fiber S k) * (S.card - 2 + 2 * k) +
      Fintype.card (Fiber S (k - 1)) * (S.card + 1 - 2 * (k - 1)) = _
  rw [← Nat.card_eq_fintype_card (α := Fiber S k),
    ← Nat.card_eq_fintype_card (α := Fiber S (k - 1))]
  ac_rfl

private def mapHierarchy {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {S : Finset α} (H : Hierarchy S) : Hierarchy (S.map f) := by
  let g := (Finset.mapEmbedding f).toEmbedding
  have hDisj {D E : Finset α} (h : Disjoint D E) : Disjoint (g D) (g E) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y, hyD, hyEq⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hzE, hzEq⟩ := Finset.mem_map.mp hy
    exact Finset.disjoint_left.mp h hyD (f.injective (hyEq.trans hzEq.symm) ▸ hzE)
  have hm (D : Finset α) : g D ∈ H.1.map g ↔ D ∈ H.1 := Finset.mem_map' g
  refine ⟨H.1.map g, (hm S).mpr H.2.1, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨E, he, rfl⟩ := Finset.mem_map.mp hD
    obtain ⟨hn, hs⟩ := H.2.2.1 E he
    exact ⟨hn.map, Finset.map_subset_map.mpr hs⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa [g] using (hm {y}).mpr (H.2.2.2.1 y hy)
  · intro A hA B hB
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hB
    change D.map f ⊆ E.map f ∨ E.map f ⊆ D.map f ∨ Disjoint (g D) (g E)
    rcases H.2.2.2.2.1 D hD E hE with h | h | h
    · exact Or.inl (Finset.map_subset_map.mpr h)
    · exact Or.inr (Or.inl (Finset.map_subset_map.mpr h))
    · exact Or.inr (Or.inr (hDisj h))
  · intro A hA hcard
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hA
    change 1 < (D.map f).card at hcard
    have hc : 1 < D.card := by simpa using hcard
    obtain ⟨E, hE, F, hF, hd, hu⟩ := H.2.2.2.2.2 D hD hc
    exact ⟨g E, (hm E).mpr hE, g F, (hm F).mpr hF, hDisj hd,
      by simp [g, ← Finset.map_union, hu]⟩

private noncomputable def mapHierarchyEquiv {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ↪ β) (S : Finset α) (hs : S.Nonempty) :
    Hierarchy S ≃ Hierarchy (S.map f) := by
  have hinj : Function.Injective (mapHierarchy f (S := S)) := by
    intro H G h
    exact Subtype.ext (Finset.map_injective ((Finset.mapEmbedding f).toEmbedding)
      (congrArg Subtype.val h))
  refine Equiv.ofBijective _ (hinj.bijective_of_nat_card_le ?_)
  rw [nat_card_binaryHierarchy S hs, nat_card_binaryHierarchy (S.map f) hs.map,
    Finset.card_map]

private theorem score_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {S : Finset α} (H : Hierarchy S) :
    score (mapHierarchy f H) = score H := by
  let g := (Finset.mapEmbedding f).toEmbedding
  have hcard (E : Finset α) : (g E).card = E.card := Finset.card_map _
  have hfilter (p : ℕ → Prop) [DecidablePred p] :
      ((H.1.map g).filter fun D => p D.card) =
        (H.1.filter fun D => p D.card).map g := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨E, hE, rfl⟩, hp⟩
      exact ⟨E, ⟨hE, hcard E ▸ hp⟩, rfl⟩
    · rintro ⟨E, ⟨hE, hp⟩, rfl⟩
      exact ⟨⟨E, hE, rfl⟩, (hcard E).symm ▸ hp⟩
  change ((H.1.map g).filter fun D => D.card = 2).card +
    ((H.1.map g).filter fun D => D.card + 1 = (S.map f).card).card = _
  rw [Finset.card_map, hfilter (· = 2), hfilter (fun c => c + 1 = S.card),
    Finset.card_map, Finset.card_map]
  rfl

private theorem card_classes_eq {n k : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    Nat.card (classesWith n (· = k)) = Nat.card (Fiber (Finset.univ.erase r) k) := by
  rw [classesWith_eq]
  apply Nat.card_congr ((quotEquivHierarchy r).subtypeEquiv _)
  intro q
  induction q using Quot.ind with
  | mk T =>
    change cherryCount T = k ↔
      score ⟨clusterSet T r, isBinaryHierarchy_clusterSet T r⟩ = k
    rw [cherryCount_clusters T r (by simpa using hn)]

private theorem card_classes_succ (n k : ℕ) (hn : 4 ≤ n) (hk : 0 < k) :
    (Nat.card (classesWith (n + 1) (· = k)) : ℝ) =
      ((n : ℝ) + 2 * k - 3) * Nat.card (classesWith n (· = k)) +
        ((n : ℝ) - 2 * k + 2) * Nat.card (classesWith n (· = k - 1)) := by
  classical
  let r : Fin n := ⟨0, by omega⟩
  let f : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
  let a := Fin.last n
  let S₀ := (Finset.univ : Finset (Fin n)).erase r
  let S := S₀.map f
  have hS₀ : S₀.card = n - 1 := by simp [S₀]
  have hS : S.card = n - 1 := by simpa [S] using hS₀
  have hs : 3 ≤ S.card := by omega
  have ha : a ∉ S := by
    simp [S, f, a, Finset.mem_map]
  have hfull : insert a S = Finset.univ.erase (f r) := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · have hne : Fin.last n ≠ r.castSucc := (Fin.castSucc_ne_last r).symm
      simp [a, f, hne]
    · simp [a, Finset.mem_map, S, S₀, f]
  have hmap (j : ℕ) :
      Nat.card (classesWith n (· = j)) = Nat.card (Fiber S j) := by
    rw [card_classes_eq hn r]
    let e := mapHierarchyEquiv f S₀ (Finset.card_pos.mp (by omega))
    exact Nat.card_congr (e.subtypeEquiv (fun H => by
      change score H = j ↔ score (mapHierarchy f H) = j
      rw [score_map]))
  rw [card_classes_eq (show 4 ≤ n + 1 by omega) (f r), ← hfull, hmap, hmap,
    card_fiber_succ ha hs k hk, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  congr 1
  · have he : S.card - 2 + 2 * k = n - 3 + 2 * k := by omega
    rw [he, Nat.cast_add, Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_mul]
    push_cast
    ring
  · have hsk : S.card + 1 = n := by omega
    rw [hsk]
    by_cases hle : 2 * (k - 1) ≤ n
    · rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega)]
      push_cast
      ring
    · let : IsEmpty (Fiber S (k - 1)) := ⟨fun H => by
        have hb := score_bound H.1 hs
        rw [H.2, hsk] at hb
        exact hle hb⟩
      simp [Nat.card_eq_fintype_card]

/-- **The PDA cherry recursion** (Choi, Thompson and Wu, Theorem 3, Eq. (23)).
For `n ≥ 4` and `1 < k < n` the uniform cherry probabilities satisfy
`P(B_{n+1} = k) = (n + 2k - 3)/(2n - 3) P(Bₙ = k) + (n - 2k + 2)/(2n - 3) P(Bₙ = k - 1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 3, Eq. (23). -/
public theorem uniformProb_cherryCount_succ (n k : ℕ) (hn : 4 ≤ n) (hk : 1 < k)
    (hkn : k < n) :
    uniformProb (n + 1) (· = k) =
      ((n : ℝ) + 2 * k - 3) / (2 * n - 3) * uniformProb n (· = k) +
        ((n : ℝ) - 2 * k + 2) / (2 * n - 3) * uniformProb n (· = k - 1)
    := by
  have hcard := card_classes_succ n k hn (show 0 < k from lt_trans Nat.zero_lt_one hk)
  have hd : (2 * (n + 1) - 5)‼ = (2 * n - 3) * (2 * n - 5)‼ := by
    have he : 2 * (n + 1) - 5 = (2 * n - 4) + 1 := by omega
    rw [he, Nat.doubleFactorial_add_one]
    congr 1
    omega
  have hcast : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
    rw [Nat.cast_sub (show 3 ≤ 2 * n by omega)]
    push_cast
    rfl
  have hn₃ : 3 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt hk) hkn)
  unfold uniformProb
  rw [nat_card_unrootedBinaryTree (n + 1) (by omega), nat_card_unrootedBinaryTree n hn₃,
    hd, Nat.cast_mul, hcast, hcard, div_mul_div_comm, div_mul_div_comm, ← add_div]

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
