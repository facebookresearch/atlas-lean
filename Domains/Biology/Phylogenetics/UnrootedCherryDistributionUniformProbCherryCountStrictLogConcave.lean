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
import all MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict log-concavity of the PDA cherry law

`uniformProb_cherryCount_strictLogConcave` proves strict log-concavity on the support of
the uniform unrooted cherry count, as in Choi, Thompson and Wu, Theorem 7, Eq. (54).
-/

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

open private clusters leaves_pos leaves_singleton equiv_clusters graft graft_root graft_node_left
  graft_node_right graft_leaves quotientClusters quotientClusters_nodup quotientClusters_card
  clusters_out Marked attach insertionEquiv marked_fiber_finite count_finite
  from MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

private def rootedCherries {X : Type} : PlaneTree X → ℕ
  | .leaf _ => 0
  | .node l r => rootedCherries l + rootedCherries r +
      if l.leaves.card = 1 ∧ r.leaves.card = 1 then 1 else 0

private def rootCherry {X : Type} : PlaneTree X → ℕ
  | .leaf _ => 0
  | .node l r => if l.leaves.card = 1 ∨ r.leaves.card = 1 then 1 else 0

-- The root leaf of the unrooted tree sits above the root of the drawing.
private def drawingCherries {X : Type} (t : PlaneTree X) : ℕ :=
  rootedCherries t + rootCherry t

private theorem rootedCherries_eq_countP {X : Type} (t : PlaneTree X) :
    rootedCherries t = (clusters t).countP (fun C => C.card = 2) := by
  induction t with
  | leaf a =>
    change 0 = ({a} ::ₘ (0 : Multiset (Multiset X))).countP (fun C => C.card = 2)
    rw [Multiset.countP_cons]
    simp
  | node l r hl hr =>
    have hlp := leaves_pos l
    have hrp := leaves_pos r
    have he : l.leaves.card + r.leaves.card = 2 ↔
        l.leaves.card = 1 ∧ r.leaves.card = 1 := by omega
    simp [rootedCherries, clusters, Multiset.countP_cons, he, hl, hr, Nat.add_comm]

private theorem rootCherry_swap {X : Type} {s t : PlaneTree X} (h : PlaneTree.Swap s t) :
    rootCherry s = rootCherry t := by
  cases h with
  | root l r => simp [rootCherry, or_comm]
  | left r h => simp [rootCherry, swap_leaves h]
  | right l h => simp [rootCherry, swap_leaves h]

private theorem drawingCherries_equiv {X : Type} {s t : PlaneTree X}
    (h : Relation.EqvGen PlaneTree.Swap s t) : drawingCherries s = drawingCherries t := by
  have hr : rootCherry s = rootCherry t := by
    induction h with
    | rel s t h => exact rootCherry_swap h
    | refl => rfl
    | symm s t h ih => exact ih.symm
    | trans s t u h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  simp only [drawingCherries, rootedCherries_eq_countP, equiv_clusters h, hr]

private theorem leaf_of_card_one {X : Type} {t : PlaneTree X} (h : t.leaves.card = 1) :
    ∃ x, t = .leaf x := by
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h
  exact ⟨x, leaves_singleton t x hx⟩

private theorem graft_singleton {X : Type} (a : X) {t : PlaneTree X} {C : Multiset X}
    (ht : t.leaves.card = 1) (hC : C ∈ clusters t) :
    rootedCherries (graft a C t) = 1 ∧ rootedCherries t = 0 := by
  obtain ⟨x, rfl⟩ := leaf_of_card_one ht
  have he : C = (PlaneTree.leaf x).leaves := by simpa [clusters, PlaneTree.leaves] using hC
  rw [he, graft_root]
  simp [rootedCherries, PlaneTree.leaves]

private theorem graft_left_cherries {X : Type} (a : X) {l r : PlaneTree X}
    {C : Multiset X} (hn : (l.leaves + r.leaves).Nodup) (hC : C ∈ clusters l) :
    rootedCherries (graft a C (.node l r)) = rootedCherries (graft a C l) + rootedCherries r ∧
    rootCherry (graft a C (.node l r)) = if r.leaves.card = 1 then 1 else 0 := by
  obtain ⟨hl, _, hd⟩ := Multiset.nodup_add.mp hn
  have hp := leaves_pos l
  have hne : (graft a C l).leaves.card ≠ 1 := by
    rw [graft_leaves a C l hl hC, Multiset.card_add, Multiset.card_singleton]
    omega
  rw [graft_node_left a C l r hC hd]
  simp [rootedCherries, rootCherry, hne]

private theorem graft_right_cherries {X : Type} (a : X) {l r : PlaneTree X}
    {C : Multiset X} (hn : (l.leaves + r.leaves).Nodup) (hC : C ∈ clusters r) :
    rootedCherries (graft a C (.node l r)) = rootedCherries l + rootedCherries (graft a C r) ∧
    rootCherry (graft a C (.node l r)) = if l.leaves.card = 1 then 1 else 0 := by
  obtain ⟨_, hr, hd⟩ := Multiset.nodup_add.mp hn
  have hp := leaves_pos r
  have hne : (graft a C r).leaves.card ≠ 1 := by
    rw [graft_leaves a C r hr hC, Multiset.card_add, Multiset.card_singleton]
    omega
  rw [graft_node_right a C l r hC hd]
  simp [rootedCherries, rootCherry, hne]

private theorem rooted_graft_root {X : Type} (a : X) (l r : PlaneTree X) :
    rootedCherries (graft a (PlaneTree.node l r).leaves (.node l r)) =
      rootedCherries (.node l r) := by
  have hl := leaves_pos l
  have hr := leaves_pos r
  have hp : l.leaves.card + r.leaves.card ≠ 1 := by omega
  rw [graft_root]
  simp [rootedCherries, PlaneTree.leaves, hp]

private theorem rootedGraft_counts {X : Type} (a : X) (t : PlaneTree X) (hn : t.leaves.Nodup) :
    (∀ C ∈ clusters t, rootedCherries (graft a C t) = rootedCherries t ∨
      rootedCherries (graft a C t) = rootedCherries t + 1) ∧
    (clusters t).countP (fun C => rootedCherries t < rootedCherries (graft a C t)) +
      2 * rootedCherries t = t.leaves.card := by
  induction t with
  | leaf x =>
    have h (C) (hC : C ∈ clusters (.leaf x)) := graft_singleton a (by simp [PlaneTree.leaves]) hC
    refine ⟨fun C hC => Or.inr (by have := h C hC; omega), ?_⟩
    have hx := h ({x} : Multiset X) (by simp [clusters])
    change ({x} ::ₘ (0 : Multiset (Multiset X))).countP
      (fun C => rootedCherries (.leaf x) < rootedCherries (graft a C (.leaf x))) +
      2 * rootedCherries (.leaf x) = 1
    rw [Multiset.countP_cons]
    simp [hx.1, hx.2]
  | node l r ihl ihr =>
    change (l.leaves + r.leaves).Nodup at hn
    obtain ⟨hl, hr, _⟩ := Multiset.nodup_add.mp hn
    obtain ⟨hleft, hcountl⟩ := ihl hl
    obtain ⟨hright, hcountr⟩ := ihr hr
    have hroot := rooted_graft_root a l r
    simp only [clusters, Multiset.mem_cons, Multiset.mem_add, Multiset.countP_cons,
      Multiset.countP_add, ← PlaneTree.leaves.eq_2, hroot, lt_self_iff_false, ite_false]
    by_cases hpair : l.leaves.card = 1 ∧ r.leaves.card = 1
    · have hbase : rootedCherries (.node l r) = 1 := by
        obtain ⟨x, rfl⟩ := leaf_of_card_one hpair.1
        obtain ⟨y, rfl⟩ := leaf_of_card_one hpair.2
        simp [rootedCherries, PlaneTree.leaves]
      have hL (C) (hC : C ∈ clusters l) :
          rootedCherries (graft a C (.node l r)) = rootedCherries (.node l r) := by
        rw [(graft_left_cherries a hn hC).1, (graft_singleton a hpair.1 hC).1, hbase]
        obtain ⟨y, rfl⟩ := leaf_of_card_one hpair.2
        rfl
      have hR (C) (hC : C ∈ clusters r) :
          rootedCherries (graft a C (.node l r)) = rootedCherries (.node l r) := by
        rw [(graft_right_cherries a hn hC).1, (graft_singleton a hpair.2 hC).1, hbase]
        obtain ⟨x, rfl⟩ := leaf_of_card_one hpair.1
        rfl
      refine ⟨?_, ?_⟩
      · intro C hC
        left
        rcases hC with rfl | hC | hC
        · exact hroot
        · exact hL C hC
        · exact hR C hC
      · have hzero (s : Multiset (Multiset X))
            (h : ∀ C ∈ s, rootedCherries (graft a C (.node l r)) = rootedCherries (.node l r)) :
            s.countP (fun C => rootedCherries (.node l r) <
              rootedCherries (graft a C (.node l r))) = 0 :=
          Multiset.countP_eq_zero.mpr fun C hC => by rw [h C hC]; exact lt_irrefl _
        rw [hzero _ hL, hzero _ hR, hbase]
        simp [PlaneTree.leaves, hpair.1, hpair.2]
    · have hbase : rootedCherries (.node l r) = rootedCherries l + rootedCherries r := by
        simp [rootedCherries, hpair]
      refine ⟨?_, ?_⟩
      · intro C hC
        rcases hC with rfl | hC | hC
        · exact Or.inl hroot
        · rw [(graft_left_cherries a hn hC).1, hbase]
          rcases hleft C hC with h | h <;> omega
        · rw [(graft_right_cherries a hn hC).1, hbase]
          rcases hright C hC with h | h <;> omega
      · have hL := Multiset.countP_congr (s := clusters l)
            (p := fun C => rootedCherries (.node l r) < rootedCherries (graft a C (.node l r)))
            (p' := fun C => rootedCherries l < rootedCherries (graft a C l))
            rfl (fun C hC => by apply propext; rw [(graft_left_cherries a hn hC).1, hbase]; omega)
        have hR := Multiset.countP_congr (s := clusters r)
            (p := fun C => rootedCherries (.node l r) < rootedCherries (graft a C (.node l r)))
            (p' := fun C => rootedCherries r < rootedCherries (graft a C r))
            rfl (fun C hC => by apply propext; rw [(graft_right_cherries a hn hC).1, hbase]; omega)
        rw [hL, hR, hbase, PlaneTree.leaves, Multiset.card_add]
        omega

private theorem drawing_graft_root {X : Type} (a : X) (l r : PlaneTree X) :
    drawingCherries (graft a (PlaneTree.node l r).leaves (.node l r)) =
      rootedCherries (.node l r) + 1 := by
  unfold drawingCherries
  rw [rooted_graft_root, graft_root]
  simp [rootCherry, PlaneTree.leaves]

private theorem drawing_graft_left {X : Type} (a : X) {l r : PlaneTree X} {C : Multiset X}
    (hn : (l.leaves + r.leaves).Nodup) (hs : ¬ (l.leaves.card = 1 ∧ r.leaves.card = 1))
    (hC : C ∈ clusters l) :
    drawingCherries (graft a C (.node l r)) + rootedCherries l =
      drawingCherries (.node l r) +
        (if l.leaves.card = 1 then rootedCherries l else rootedCherries (graft a C l)) := by
  rw [drawingCherries, (graft_left_cherries a hn hC).1, (graft_left_cherries a hn hC).2]
  by_cases hl : l.leaves.card = 1
  · have hr : r.leaves.card ≠ 1 := fun h => hs ⟨hl, h⟩
    obtain ⟨h₁, h₂⟩ := graft_singleton a hl hC
    simp [drawingCherries, rootedCherries, rootCherry, hl, hr, h₁, h₂, Nat.add_comm]
  · by_cases hr : r.leaves.card = 1 <;>
      simp [drawingCherries, rootedCherries, rootCherry, hl, hr] <;> omega

private theorem drawing_graft_right {X : Type} (a : X) {l r : PlaneTree X} {C : Multiset X}
    (hn : (l.leaves + r.leaves).Nodup) (hs : ¬ (l.leaves.card = 1 ∧ r.leaves.card = 1))
    (hC : C ∈ clusters r) :
    drawingCherries (graft a C (.node l r)) + rootedCherries r =
      drawingCherries (.node l r) +
        (if r.leaves.card = 1 then rootedCherries r else rootedCherries (graft a C r)) := by
  rw [drawingCherries, (graft_right_cherries a hn hC).1, (graft_right_cherries a hn hC).2]
  by_cases hr : r.leaves.card = 1
  · have hl : l.leaves.card ≠ 1 := fun h => hs ⟨h, hr⟩
    obtain ⟨h₁, h₂⟩ := graft_singleton a hr hC
    simp [drawingCherries, rootedCherries, rootCherry, hl, hr, h₁, h₂]
  · by_cases hl : l.leaves.card = 1 <;>
      simp [drawingCherries, rootedCherries, rootCherry, hl, hr] <;> omega

-- Grafting increases the count at the sites corresponding to leaves outside cherries.
private theorem drawingGraft_counts {X : Type} (a : X) (t : PlaneTree X)
    (hn : t.leaves.Nodup) (ht : 3 ≤ t.leaves.card) :
    (∀ C ∈ clusters t, drawingCherries (graft a C t) = drawingCherries t ∨
      drawingCherries (graft a C t) = drawingCherries t + 1) ∧
    (clusters t).countP (fun C => drawingCherries t < drawingCherries (graft a C t)) +
      2 * drawingCherries t = t.leaves.card + 1 := by
  cases t with
  | leaf x => simp [PlaneTree.leaves] at ht
  | node l r =>
    change (l.leaves + r.leaves).Nodup at hn
    change 3 ≤ (l.leaves + r.leaves).card at ht
    simp only [Multiset.card_add] at ht
    obtain ⟨hl, hr, _⟩ := Multiset.nodup_add.mp hn
    obtain ⟨hleft, hcountl⟩ := rootedGraft_counts a l hl
    obtain ⟨hright, hcountr⟩ := rootedGraft_counts a r hr
    have hs : ¬ (l.leaves.card = 1 ∧ r.leaves.card = 1) := by omega
    have hb : rootCherry (.node l r) ≤ 1 := by
      by_cases h : l.leaves.card = 1 ∨ r.leaves.card = 1 <;> simp [rootCherry, h]
    have hroot := drawing_graft_root a l r
    have hd : drawingCherries (.node l r) =
        rootedCherries l + rootedCherries r + rootCherry (.node l r) := by
      simp [drawingCherries, rootedCherries, hs]
    have hL (C) (hC : C ∈ clusters l) := drawing_graft_left a hn hs hC
    have hR (C) (hC : C ∈ clusters r) := drawing_graft_right a hn hs hC
    refine ⟨?_, ?_⟩
    · intro C hC
      change C ∈ (PlaneTree.node l r).leaves ::ₘ (clusters l + clusters r) at hC
      rcases Multiset.mem_cons.mp hC with rfl | hC
      · have he : drawingCherries (.node l r) =
            rootedCherries (.node l r) + rootCherry (.node l r) := rfl
        omega
      · rcases Multiset.mem_add.mp hC with hC | hC
        · have h := hL C hC
          by_cases h₁ : l.leaves.card = 1
          · simp only [h₁, ite_true] at h
            exact Or.inl (by omega)
          · simp only [h₁, ite_false] at h
            rcases hleft C hC with he | he <;> omega
        · have h := hR C hC
          by_cases h₁ : r.leaves.card = 1
          · simp only [h₁, ite_true] at h
            exact Or.inl (by omega)
          · simp only [h₁, ite_false] at h
            rcases hright C hC with he | he <;> omega
    · let inc := fun C =>
        drawingCherries (.node l r) < drawingCherries (graft a C (.node l r))
      have hcl : (clusters l).countP inc =
          if l.leaves.card = 1 then 0 else
            (clusters l).countP (fun C => rootedCherries l < rootedCherries (graft a C l)) := by
        by_cases h : l.leaves.card = 1
        · simp only [h, ite_true]
          exact Multiset.countP_eq_zero.mpr fun C hC => by
            have he := hL C hC
            simp only [h, ite_true] at he
            change ¬ drawingCherries (.node l r) < drawingCherries (graft a C (.node l r))
            omega
        · simp only [h, ite_false]
          refine Multiset.countP_congr rfl ?_
          intro C hC
          have he := hL C hC
          simp only [h, ite_false] at he
          apply propext
          unfold inc
          omega
      have hcr : (clusters r).countP inc =
          if r.leaves.card = 1 then 0 else
            (clusters r).countP (fun C => rootedCherries r < rootedCherries (graft a C r)) := by
        by_cases h : r.leaves.card = 1
        · simp only [h, ite_true]
          exact Multiset.countP_eq_zero.mpr fun C hC => by
            have he := hR C hC
            simp only [h, ite_true] at he
            change ¬ drawingCherries (.node l r) < drawingCherries (graft a C (.node l r))
            omega
        · simp only [h, ite_false]
          refine Multiset.countP_congr rfl ?_
          intro C hC
          have he := hR C hC
          simp only [h, ite_false] at he
          apply propext
          unfold inc
          omega
      have hinc : inc (PlaneTree.node l r).leaves ↔ rootCherry (.node l r) = 0 := by
        change drawingCherries (.node l r) <
          drawingCherries (graft a (PlaneTree.node l r).leaves (.node l r)) ↔ _
        have he : drawingCherries (.node l r) =
            rootedCherries (.node l r) + rootCherry (.node l r) := rfl
        omega
      change ((PlaneTree.node l r).leaves ::ₘ (clusters l + clusters r)).countP inc +
        2 * drawingCherries (.node l r) = (l.leaves + r.leaves).card + 1
      simp only [Multiset.countP_cons, Multiset.countP_add, hinc, hcl, hcr, hd, Multiset.card_add]
      by_cases h₁ : l.leaves.card = 1 <;> by_cases h₂ : r.leaves.card = 1 <;>
        simp [rootCherry, h₁, h₂] at * <;> omega

open private leafSet clusterFinset leafSet_node leafSet_nonempty mem_clusterFinset_sub
  leafSet_mem nodup_disjoint isBinaryHierarchy_clusterFinset eq_union_or_subset_of_subset_union
  rootedEquivHierarchy cluster_mem exists_root_nbr degree_label exists_label label_ne_root
  adj_unique_of_degree_one cluster_label two_children ancestor_unique beyond_of_child
  exists_child_toward cluster_injective
  from MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
open private cherryAt cherry_iff_cluster classesWith_eq classCherryCount
  from Domains.Biology.ComputationalBiology.CherryDistribution

private theorem leafSet_card {X : Type} [DecidableEq X] (t : PlaneTree X) (h : t.leaves.Nodup) :
    (leafSet t).card = t.leaves.card :=
  Multiset.toFinset_card_of_nodup h

private theorem rootedCherries_eq_filter {X : Type} [DecidableEq X] (t : PlaneTree X)
    (hn : t.leaves.Nodup) :
    rootedCherries t = ((clusterFinset t).filter (fun C => C.card = 2)).card := by
  induction t with
  | leaf x => simp [rootedCherries, clusterFinset, Finset.filter_singleton]
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := nodup_disjoint hn
    have hcl := leafSet_card l hl
    have hcr := leafSet_card r hr
    have hlp := leaves_pos l
    have hrp := leaves_pos r
    have hdis : Disjoint (clusterFinset l) (clusterFinset r) := by
      rw [Finset.disjoint_left]
      intro C hC hC'
      obtain ⟨x, hx⟩ := (mem_clusterFinset_sub l C hC).1
      exact Finset.disjoint_left.mp hd ((mem_clusterFinset_sub l C hC).2 hx)
        ((mem_clusterFinset_sub r C hC').2 hx)
    have htop : leafSet l ∪ leafSet r ∉ clusterFinset l ∪ clusterFinset r := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · have := Finset.card_le_card (mem_clusterFinset_sub l _ h).2
        rw [Finset.card_union_of_disjoint hd, hcl, hcr] at this
        omega
      · have := Finset.card_le_card (mem_clusterFinset_sub r _ h).2
        rw [Finset.card_union_of_disjoint hd, hcl, hcr] at this
        omega
    have hun :
        ((clusterFinset l ∪ clusterFinset r).filter (fun C => C.card = 2)).card =
          rootedCherries l + rootedCherries r := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← ihl hl, ← ihr hr]
    have he : (leafSet l ∪ leafSet r).card = 2 ↔
        l.leaves.card = 1 ∧ r.leaves.card = 1 := by
      rw [Finset.card_union_of_disjoint hd, hcl, hcr]
      omega
    by_cases hp : l.leaves.card = 1 ∧ r.leaves.card = 1
    · simp [rootedCherries, clusterFinset, hp, he, Finset.filter_insert, htop, hun]
    · simp [rootedCherries, clusterFinset, hp, he, Finset.filter_insert, hun]

private theorem hierarchy_has_almost_full_iff {X : Type} [DecidableEq X]
    {S L R : Finset X} {H : Finset (Finset X)} (hH : IsBinaryHierarchy S H)
    (hL : L ∈ H) (hR : R ∈ H) (hd : Disjoint L R) (hu : L ∪ R = S) :
    (∃ C ∈ H, C.card + 1 = S.card) ↔ L.card = 1 ∨ R.card = 1 := by
  have hc : S.card = L.card + R.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  have hl := (hH.2.1 L hL).1.card_pos
  have hr := (hH.2.1 R hR).1.card_pos
  constructor
  · rintro ⟨C, hC, hsz⟩
    have hsub : C ⊆ L ∪ R := hu ▸ (hH.2.1 C hC).2
    rcases eq_union_or_subset_of_subset_union hH hC hL hR hd hsub with he | hs | hs
    · rw [he, hu] at hsz
      omega
    · have := Finset.card_le_card hs
      exact Or.inr (by omega)
    · have := Finset.card_le_card hs
      exact Or.inl (by omega)
  · rintro (h | h)
    · exact ⟨R, hR, by omega⟩
    · exact ⟨L, hL, by omega⟩

private theorem rootCherry_eq_of_hierarchy {X : Type} [DecidableEq X]
    (t : PlaneTree X) (hn : t.leaves.Nodup) (ht : 3 ≤ t.leaves.card) :
    rootCherry t =
      if ∃ C ∈ clusterFinset t, C.card + 1 = (leafSet t).card then 1 else 0 := by
  cases t with
  | leaf x => simp [PlaneTree.leaves] at ht
  | node l r =>
    obtain ⟨hl, hr, hd⟩ := nodup_disjoint hn
    have hL : leafSet l ∈ clusterFinset (.node l r) := by simp [clusterFinset, leafSet_mem]
    have hR : leafSet r ∈ clusterFinset (.node l r) := by simp [clusterFinset, leafSet_mem]
    have he := hierarchy_has_almost_full_iff (isBinaryHierarchy_clusterFinset _ hn) hL hR hd
      (leafSet_node l r).symm
    simp [rootCherry, he, leafSet_card l hl, leafSet_card r hr]

private theorem root_children_split {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) {p u v : T.V} (hp : T.G.degree p = 3)
    (huv : u ≠ v) (hpu : T.G.Adj p u) (hpv : T.G.Adj p v)
    (hdu : T.G.dist (T.label a) u = T.G.dist (T.label a) p + 1)
    (hdv : T.G.dist (T.label a) v = T.G.dist (T.label a) p + 1)
    (hall : ∀ x, T.G.Adj p x → T.G.dist (T.label a) x = T.G.dist (T.label a) p + 1 →
      x = u ∨ x = v) :
    Disjoint (cluster T a u) (cluster T a v) ∧
      cluster T a u ∪ cluster T a v = cluster T a p := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    rw [cluster_mem] at hx hy
    exact huv (ancestor_unique T.isTree _ u v rfl hx.2 hy.2 (hdu.trans hdv.symm))
  · ext x
    simp only [Finset.mem_union, cluster_mem]
    constructor
    · rintro (⟨hx, hb⟩ | ⟨hx, hb⟩)
      · exact ⟨hx, beyond_of_child T.isTree.connected hpu hdu hb⟩
      · exact ⟨hx, beyond_of_child T.isTree.connected hpv hdv hb⟩
    · rintro ⟨hx, hb⟩
      have hne : p ≠ T.label x := by
        intro h
        have hdeg := degree_label T x
        rw [← h, hp] at hdeg
        omega
      obtain ⟨c, hc, hdc, hcb⟩ := exists_child_toward T.isTree.connected hb hne
      rcases hall c hc hdc with rfl | rfl
      · exact Or.inl ⟨hx, hcb⟩
      · exact Or.inr ⟨hx, hcb⟩

private theorem root_cherry_card {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) (hn : 4 ≤ Fintype.card X)
    (F : Finset (Finset X))
    (hF : ∀ C, C ∈ F ↔ C.card = 2 ∧ cherryAt T C ∧ a ∈ C) :
    F.card = if ∃ C ∈ clusterSet T a, C.card + 1 = (Finset.univ.erase a).card then 1 else 0 := by
  obtain ⟨p, hap, hp⟩ := exists_root_nbr T a
  have hsz : 3 ≤ (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hpa : p ≠ T.label a := hap.ne.symm
  have hp3 : T.G.degree p = 3 := by
    apply T.degree_eq_three
    intro h
    obtain ⟨x, hxp⟩ := exists_label T h
    have hxa : x ≠ a := fun he => hpa (hxp.symm.trans (congrArg
      (fun y => (T.label y : T.V)) he))
    rw [← hxp, cluster_label T hxa] at hp
    rw [← hp, Finset.card_singleton] at hsz
    omega
  obtain ⟨u, v, huv, hpu, hpv, hdu, hdv, hall⟩ := two_children T.isTree hp3 hpa
  obtain ⟨hdis, hsplit⟩ := root_children_split T a hp3 huv hpu hpv hdu hdv hall
  rw [hp] at hsplit
  have hsum := Finset.card_union_of_disjoint hdis
  rw [hsplit] at hsum
  have hdp := SimpleGraph.dist_eq_one_iff_adj.mpr hap
  have hua : u ≠ T.label a := by
    intro he
    rw [he, SimpleGraph.dist_self] at hdu
    omega
  have hva : v ≠ T.label a := by
    intro he
    rw [he, SimpleGraph.dist_self] at hdv
    omega
  have hmem (w : T.V) : cluster T a w ∈ clusterSet T a :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [if_congr (hierarchy_has_almost_full_iff (isBinaryHierarchy_clusterSet T a) (hmem u)
    (hmem v) hdis hsplit) rfl rfl]
  have hpair (x : X) (hx : x ≠ a) :
      cherryAt T {a, x} ↔ (T.label x : T.V) = u ∨ (T.label x : T.V) = v := by
    constructor
    · rintro ⟨w, hw⟩
      have hwa := hw a (by simp)
      have hwx := hw x (by simp)
      have he := adj_unique_of_degree_one (degree_label T a) hwa hap
      subst w
      apply hall _ hwx.symm
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hwx with hh | hh
      · exact hh
      · have hpos := T.isTree.connected.pos_dist_of_ne (label_ne_root T hx).symm
        omega
    · rintro (he | he)
      · refine ⟨p, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hap
        · rw [Finset.mem_singleton.mp hy, he]
          exact hpu.symm
      · refine ⟨p, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hap
        · rw [Finset.mem_singleton.mp hy, he]
          exact hpv.symm
  have hsingle (w : T.V) (hw : w ≠ T.label a) :
      (cluster T a w).card = 1 ↔ ∃ x : X, (T.label x : T.V) = w := by
    constructor
    · intro hc
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      have ha : x ≠ a := (cluster_mem T a w x).mp (hx ▸ Finset.mem_singleton_self x) |>.1
      exact ⟨x, cluster_injective T a (label_ne_root T ha) hw ((cluster_label T ha).trans hx.symm)⟩
    · rintro ⟨x, rfl⟩
      have ha : x ≠ a := fun he => hw (congrArg (fun y => (T.label y : T.V)) he)
      rw [cluster_label T ha, Finset.card_singleton]
  have hform (C : Finset X) (hC : C ∈ F) :
      ∃ x : X, x ≠ a ∧ C = {a, x} := by
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp ((hF C).mp hC).1
    have ha : a = b ∨ a = c := by simpa using ((hF {b, c}).mp hC).2.2
    rcases ha with rfl | rfl
    · exact ⟨c, hbc.symm, rfl⟩
    · exact ⟨b, hbc, Finset.pair_comm _ _⟩
  have hOne (w w' : T.V) (hw : w ≠ T.label a)
      (hs : (cluster T a w).card = 1) (hs' : (cluster T a w').card ≠ 1)
      (hw' : w' ≠ T.label a)
      (hm : ∀ x ≠ a, cherryAt T {a, x} ↔ (T.label x : T.V) = w ∨ (T.label x : T.V) = w') :
      F.card = 1 := by
    obtain ⟨x, hx⟩ := (hsingle w hw).mp hs
    have hxa : x ≠ a := fun he => hw (hx.symm.trans (congrArg (fun y => (T.label y : T.V)) he))
    apply Finset.card_eq_one.mpr
    refine ⟨{a, x}, ?_⟩
    ext C
    rw [Finset.mem_singleton]
    constructor
    · intro hC
      obtain ⟨y, hya, rfl⟩ := hform C hC
      rcases (hm y hya).mp ((hF {a, y}).mp hC).2.1 with he | he
      · rw [T.label.injective (Subtype.ext (he.trans hx.symm))]
      · exact (hs' ((hsingle w' hw').mpr ⟨y, he⟩)).elim
    · rintro rfl
      exact (hF _).mpr ⟨Finset.card_pair hxa.symm, (hm x hxa).mpr (Or.inl hx), by simp⟩
  by_cases hu : (cluster T a u).card = 1
  · rw [ite_eq_left (Or.inl hu)]
    exact hOne u v hua hu (by omega) hva hpair
  · by_cases hv : (cluster T a v).card = 1
    · rw [ite_eq_left (Or.inr hv)]
      exact hOne v u hva hv hu hua fun x hx => (hpair x hx).trans or_comm
    · rw [ite_eq_right (not_or.mpr ⟨hu, hv⟩), Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hC
      obtain ⟨x, hx, rfl⟩ := hform C hC
      rcases (hpair x hx).mp ((hF {a, x}).mp hC).2.1 with he | he
      · exact hu ((hsingle u hua).mpr ⟨x, he⟩)
      · exact hv ((hsingle v hva).mpr ⟨x, he⟩)

-- Cherries away from the root leaf are exactly the two-element clusters.
private theorem cherryCount_eq_drawing {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) (hn : 4 ≤ Fintype.card X)
    (t : PlaneTree.On (Finset.univ.erase a)) (hT : clusterSet T a = clusterFinset t.1) :
    cherryCount T = drawingCherries t.1 := by
  classical
  let F := ((Finset.univ : Finset X).powersetCard 2).filter (cherryAt T)
  have hF (C : Finset X) : C ∈ F ↔ C.card = 2 ∧ cherryAt T C := by
    simp [F, Finset.mem_powersetCard]
  let A := F.filter (fun C => a ∈ C)
  let B := F.filter (fun C => a ∉ C)
  have hA (C : Finset X) : C ∈ A ↔ C.card = 2 ∧ cherryAt T C ∧ a ∈ C := by
    simp [A, hF, and_assoc]
  have hB : B = (clusterSet T a).filter (fun C => C.card = 2) := by
    ext C
    simp only [B, Finset.mem_filter, hF]
    constructor
    · rintro ⟨⟨hc, hch⟩, ha⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      have hx : x ≠ a := fun he => ha (he ▸ Finset.mem_insert_self x {y})
      have hy : y ≠ a := fun he =>
        ha (he ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
      exact ⟨(cherry_iff_cluster T a x y hx hy hxy hn).mp (by simpa [cherryAt] using hch), hc⟩
    · rintro ⟨hcl, hc⟩
      have hsub := ((isBinaryHierarchy_clusterSet T a).2.1 C hcl).2
      have ha : a ∉ C := fun h => Finset.notMem_erase a _ (hsub h)
      refine ⟨⟨hc, ?_⟩, ha⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      have hx : x ≠ a := fun he => ha (he ▸ Finset.mem_insert_self x {y})
      have hy : y ≠ a := fun he =>
        ha (he ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
      simpa [cherryAt] using (cherry_iff_cluster T a x y hx hy hxy hn).mpr hcl
  have hcount : cherryCount T = F.card := by
    let e : {C : Finset X // C.card = 2 ∧ cherryAt T C} ≃ F :=
      Equiv.subtypeEquivRight fun C => (hF C).symm
    change Nat.card {C : Finset X // C.card = 2 ∧ cherryAt T C} = _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsplit : B.card + A.card = F.card :=
    (Nat.add_comm _ _).trans (Finset.card_filter_add_card_filter_not (s := F) (fun C => a ∈ C))
  have ht : t.1.leaves.Nodup := t.2.symm ▸ (Finset.univ.erase a).nodup
  have hs : leafSet t.1 = Finset.univ.erase a := by
    unfold leafSet
    rw [t.2]
    ext x
    exact Multiset.mem_toFinset
  have ht3 : 3 ≤ t.1.leaves.card := by
    rw [← leafSet_card t.1 ht, hs, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    omega
  rw [hcount, ← hsplit, hB, root_cherry_card T a hn A hA, hT]
  simp only [← congrArg Finset.card hs, ← rootCherry_eq_of_hierarchy t.1 ht ht3,
    ← rootedCherries_eq_filter t.1 ht]
  rfl

private noncomputable def treeCherries {X : Type} {S : Finset X} :
    RootedBinaryTree S → ℕ :=
  Quotient.lift (fun t : PlaneTree.On S => drawingCherries t.1)
    (fun _ _ h => drawingCherries_equiv h)

private noncomputable def treeCount {X : Type} (S : Finset X) (k : ℕ) : ℕ :=
  Nat.card {t : RootedBinaryTree S // treeCherries t = k}

private theorem treeCherries_out {X : Type} {S : Finset X} (t : RootedBinaryTree S) :
    drawingCherries t.out.1 = treeCherries t :=
  congrArg treeCherries (Quotient.out_eq t)

private theorem rootedCherries_pos {X : Type} (t : PlaneTree X) (h : 2 ≤ t.leaves.card) :
    0 < rootedCherries t := by
  induction t with
  | leaf x => simp [PlaneTree.leaves] at h
  | node l r ihl ihr =>
    have hl := leaves_pos l
    have hr := leaves_pos r
    by_cases h₁ : l.leaves.card = 1
    · by_cases h₂ : r.leaves.card = 1
      · simp [rootedCherries, h₁, h₂]
      · have := ihr (by omega)
        simp only [rootedCherries]
        omega
    · have := ihl (by omega)
      simp only [rootedCherries]
      omega

private theorem treeCherries_support {X : Type} {S : Finset X} (hS : 3 ≤ S.card)
    (t : RootedBinaryTree S) :
    2 ≤ treeCherries t ∧ 2 * treeCherries t ≤ S.card + 1 := by
  rw [← treeCherries_out]
  have hn := t.out.2.symm ▸ S.nodup
  have hc : t.out.1.leaves.card = S.card := congrArg Multiset.card t.out.2
  obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨?_, by have := (drawingGraft_counts a _ hn (hc ▸ hS)).2; omega⟩
  have ht : 3 ≤ t.out.1.leaves.card := hc ▸ hS
  generalize t.out.1 = T at ht ⊢
  cases T with
  | leaf x => simp [PlaneTree.leaves] at ht
  | node l r =>
    simp only [PlaneTree.leaves, Multiset.card_add] at ht
    have hl := leaves_pos l
    have hr := leaves_pos r
    by_cases h₁ : l.leaves.card = 1
    · have := rootedCherries_pos r (by omega)
      simp [drawingCherries, rootedCherries, rootCherry, h₁]
      omega
    · have := rootedCherries_pos l (by omega)
      by_cases h₂ : r.leaves.card = 1
      · simp [drawingCherries, rootedCherries, rootCherry, h₁, h₂]
        omega
      · have := rootedCherries_pos r (by omega)
        simp [drawingCherries, rootedCherries, rootCherry, h₁, h₂]
        omega

private theorem treeCount_eq_zero {X : Type} {S : Finset X} (hS : 3 ≤ S.card) (k : ℕ)
    (hk : k < 2 ∨ S.card + 1 < 2 * k) :
    treeCount S k = 0 := by
  have : IsEmpty {t : RootedBinaryTree S // treeCherries t = k} := ⟨fun t => by
    have h := treeCherries_support hS t.1
    have he := t.2
    omega⟩
  simp [treeCount]

private theorem treeCount_base {X : Type} {S : Finset X} (hS : S.card = 3) :
    treeCount S 2 = 3 := by
  have h (t : RootedBinaryTree S) : treeCherries t = 2 := by
    have := treeCherries_support (by omega : 3 ≤ S.card) t
    omega
  let e : {t : RootedBinaryTree S // treeCherries t = 2} ≃ RootedBinaryTree S :=
    Equiv.subtypeUnivEquiv h
  unfold treeCount
  rw [Nat.card_congr e, nat_card_rootedBinaryTree S (Finset.card_pos.mp (by omega)), hS]
  rfl

private theorem card_sites {X : Type} (M : Multiset X) (hn : M.Nodup)
    (P : X → Prop) [DecidablePred P] :
    Nat.card {c : {c // c ∈ M} // P c.1} = M.countP P := by
  classical
  let e : {c : {c // c ∈ M} // P c.1} ≃ (M.filter P).toFinset :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun c => by simp [and_comm])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (hn.filter _), Multiset.countP_eq_card_filter]

private theorem sum_ite_const {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] (b : ℕ) :
    (∑ x : X, if P x then b else 0) = Nat.card {x // P x} * b := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

-- Count insertions by the old cherry count and whether grafting adds a cherry.
private theorem treeCount_step {X : Type} [DecidableEq X] (S : Finset X) (a : X)
    (ha : a ∉ S) (hS : 3 ≤ S.card) (k : ℕ) :
    treeCount (insert a S) (k + 1) =
      treeCount S (k + 1) * (S.card + 2 * (k + 1) - 2) +
      treeCount S k * (S.card + 1 - 2 * k) := by
  classical
  have hne := Finset.card_pos.mp (by omega : 0 < S.card)
  have : Finite (RootedBinaryTree S) := (count_finite S hne).1
  let : Fintype (RootedBinaryTree S) := Fintype.ofFinite _
  have (t : RootedBinaryTree S) : Finite {C // C ∈ quotientClusters S t} := marked_fiber_finite S t
  let attachAt := attach S a ha
  let e : {t : RootedBinaryTree (insert a S) // treeCherries t = k + 1} ≃
      {m : Marked S // treeCherries (attachAt m) = k + 1} :=
    (insertionEquiv S a ha hne).subtypeEquiv fun t => by
      change treeCherries t = k + 1 ↔ treeCherries
        ((insertionEquiv S a ha hne).symm ((insertionEquiv S a ha hne) t)) = k + 1
      rw [Equiv.symm_apply_apply]
  let e' : {m : Marked S // treeCherries (attachAt m) = k + 1} ≃
      Σ t : RootedBinaryTree S,
        {C : {C // C ∈ quotientClusters S t} // treeCherries (attachAt ⟨t, C⟩) = k + 1} :=
    { toFun := fun m => ⟨m.1.1, m.1.2, m.2⟩
      invFun := fun m => ⟨⟨m.1, m.2.1⟩, m.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfiber (t : RootedBinaryTree S) :
      Nat.card {C : {C // C ∈ quotientClusters S t} //
        treeCherries (attachAt ⟨t, C⟩) = k + 1} =
      (if treeCherries t = k + 1 then S.card + 2 * (k + 1) - 2 else 0) +
      (if treeCherries t = k then S.card + 1 - 2 * k else 0) := by
    let T := t.out.1
    have hn : T.leaves.Nodup := t.out.2.symm ▸ S.nodup
    have hc : T.leaves.card = S.card := congrArg Multiset.card t.out.2
    have hC := (clusters_out S t).symm
    have hnd := quotientClusters_nodup S t
    have htotal := quotientClusters_card S t
    have hscore : drawingCherries T = treeCherries t := treeCherries_out t
    obtain ⟨hstep, hsites⟩ := drawingGraft_counts a T hn (hc ▸ hS)
    let P := fun C => drawingCherries (graft a C T) = k + 1
    let I := fun C => drawingCherries T < drawingCherries (graft a C T)
    have hcard : Nat.card {C : {C // C ∈ quotientClusters S t} //
        treeCherries (attachAt ⟨t, C⟩) = k + 1} = (quotientClusters S t).countP P :=
      card_sites _ hnd P
    rw [hcard, hC, ← hscore]
    change (clusters T).countP I + 2 * drawingCherries T = T.leaves.card + 1 at hsites
    have htotal' : (clusters T).card = 2 * S.card - 1 := hC ▸ htotal
    have hsplit := Multiset.card_eq_countP_add_countP I (clusters T)
    by_cases hstay : drawingCherries T = k + 1
    · have hp : (clusters T).countP P = (clusters T).countP (fun c => ¬ I c) := by
        refine Multiset.countP_congr rfl fun c hm => propext ?_
        unfold P I
        rcases hstep c hm with he | he <;> omega
      rw [hp]
      simp [hstay]
      omega
    · by_cases hinc : drawingCherries T = k
      · have hp : (clusters T).countP P = (clusters T).countP I := by
          refine Multiset.countP_congr rfl fun c hm => propext ?_
          unfold P I
          rcases hstep c hm with he | he <;> omega
        rw [hp]
        simp [hinc]
        omega
      · simp only [hstay, hinc, ite_false, add_zero]
        refine Multiset.countP_eq_zero.mpr fun c hm => ?_
        unfold P
        rcases hstep c hm with he | he <;> omega
  change Nat.card {t : RootedBinaryTree (insert a S) // treeCherries t = k + 1} = _
  rw [Nat.card_congr (e.trans e'), Nat.card_sigma]
  simp_rw [hfiber, Finset.sum_add_distrib, sum_ite_const]
  rfl

private theorem unrooted_treeCount (n : ℕ) (hn : 4 ≤ n) (a : Fin n) (k : ℕ) :
    Nat.card (classesWith n (· = k)) = treeCount (Finset.univ.erase a) k := by
  classical
  let e := (quotEquivHierarchy a).trans (rootedEquivHierarchy (Finset.univ.erase a)).symm
  have h (q : TreeClass n) : classCherryCount n q = treeCherries (e q) := by
    induction q using Quot.ind with
    | mk T =>
      let t := (e (Quot.mk _ T)).out
      have hT : clusterSet T a = clusterFinset t.1 := by
        have he := congrArg (fun x => ((rootedEquivHierarchy (Finset.univ.erase a)) x).1)
          (Quotient.out_eq (e (Quot.mk _ T)))
        change clusterFinset t.1 = ((rootedEquivHierarchy (Finset.univ.erase a))
          (e (Quot.mk _ T))).1 at he
        rw [Equiv.trans_apply, Equiv.apply_symm_apply] at he
        exact he.symm
      change cherryCount T = treeCherries (e (Quot.mk _ T))
      rw [← treeCherries_out]
      exact cherryCount_eq_drawing T a (by simpa using hn) t hT
  rw [classesWith_eq]
  exact Nat.card_congr (e.subtypeEquiv fun q => by change classCherryCount n q = k ↔ _; rw [h])

open scoped Nat

private noncomputable def cherryNumerator (n : ℕ) : ℝ :=
  (n ! : ℝ) * ((n - 4)! : ℝ)

private noncomputable def cherryDenominator (n k : ℕ) : ℝ :=
  4 ^ (k - 1) * (k ! : ℝ) * ((k - 2)! : ℝ) * ((n - 2 * k)! : ℝ)

private noncomputable def cherryFormula (n k : ℕ) : ℝ :=
  if 2 ≤ k ∧ 2 * k ≤ n then cherryNumerator n / cherryDenominator n k else 0

private theorem factorial_cast_pos (m : ℕ) : 0 < (m ! : ℝ) := by
  exact_mod_cast Nat.factorial_pos m

private theorem cherryDenominator_pos (n k : ℕ) : 0 < cherryDenominator n k := by
  unfold cherryDenominator
  exact mul_pos (mul_pos (mul_pos (by positivity) (factorial_cast_pos _))
    (factorial_cast_pos _)) (factorial_cast_pos _)

private theorem cherryFormula_pos (n k : ℕ) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    0 < cherryFormula n k := by
  simp only [cherryFormula, hk, hkn, and_self, ite_true, cherryNumerator]
  exact div_pos (mul_pos (factorial_cast_pos _) (factorial_cast_pos _))
    (cherryDenominator_pos _ _)

private theorem factorial_cast_succ (m : ℕ) : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

private theorem factorial_cast_pred (m : ℕ) (hm : 1 ≤ m) :
    (m ! : ℝ) = (m : ℝ) * ((m - 1)! : ℝ) := by
  have he : m - 1 + 1 = m := by omega
  have he' : (m - 1).succ = m := he
  simpa only [← Nat.cast_succ, he, he'] using factorial_cast_succ (m - 1)

private theorem cherryNumerator_succ (n : ℕ) (hn : 4 ≤ n) :
    cherryNumerator (n + 1) = ((n : ℝ) + 1) * ((n : ℝ) - 3) * cherryNumerator n := by
  unfold cherryNumerator
  rw [show n + 1 - 4 = (n - 4) + 1 by omega, factorial_cast_succ n,
    factorial_cast_succ (n - 4), Nat.cast_sub hn, Nat.cast_ofNat]
  ring

private theorem cherryDenominator_succ (n k : ℕ) (hkn : 2 * k ≤ n) :
    cherryDenominator (n + 1) k = ((n + 1 - 2 * k : ℕ) : ℝ) * cherryDenominator n k := by
  unfold cherryDenominator
  rw [show n + 1 - 2 * k = n - 2 * k + 1 by omega, factorial_cast_succ, Nat.cast_add,
    Nat.cast_one]
  ring

private theorem cherryDenominator_prev (n k : ℕ) (hk : 3 ≤ k) (hkn : 2 * k ≤ n + 1) :
    cherryDenominator n (k - 1) * (4 * (k : ℝ) * ((k : ℝ) - 2)) =
      ((n + 2 - 2 * k : ℕ) : ℝ) * cherryDenominator (n + 1) k := by
  unfold cherryDenominator
  have he : n + 2 - 2 * k - 1 = n + 1 - 2 * k := by omega
  rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 2 - 1 by omega,
    show n - 2 * (k - 1) = n + 2 - 2 * k by omega,
    factorial_cast_pred (n + 2 - 2 * k) (by omega), he,
    factorial_cast_pred k (by omega), factorial_cast_pred (k - 2) (by omega),
    show k - 1 = (k - 2) + 1 by omega, pow_succ]
  rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  ring

private theorem cherryFormula_step (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    cherryFormula (n + 1) k =
      cherryFormula n k * ((n + 2 * k - 3 : ℕ) : ℝ) +
      cherryFormula n (k - 1) * ((n + 2 - 2 * k : ℕ) : ℝ) := by
  let b : ℝ := ((n : ℝ) + 1) * ((n : ℝ) - 3)
  have hb : 0 < b := by
    have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    unfold b
    exact mul_pos (by linarith) (by linarith)
  have hnum : cherryNumerator (n + 1) = b * cherryNumerator n := cherryNumerator_succ n hn
  have hnew : cherryFormula (n + 1) k = cherryNumerator (n + 1) / cherryDenominator (n + 1) k := by
    simp [cherryFormula, hk, hkn]
  have hstay : b * cherryFormula n k = cherryFormula (n + 1) k * ((n + 1 - 2 * k : ℕ) : ℝ) := by
    by_cases h : 2 * k ≤ n
    · have hpos : (0 : ℝ) < ((n + 1 - 2 * k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n + 1 - 2 * k)
      rw [hnew, hnum, cherryDenominator_succ n k h]
      simp only [cherryFormula, hk, h, and_self, ite_true]
      field_simp [hpos.ne', (cherryDenominator_pos n k).ne']
    · have he : n + 1 - 2 * k = 0 := by omega
      simp [cherryFormula, h, he]
  have hinc : b * (cherryFormula n (k - 1) * ((n + 2 - 2 * k : ℕ) : ℝ)) =
      cherryFormula (n + 1) k * (4 * (k : ℝ) * ((k : ℝ) - 2)) := by
    by_cases h : 3 ≤ k
    · have hk' : 2 ≤ k - 1 := by omega
      have hk'' : 2 * (k - 1) ≤ n := by omega
      rw [hnew, hnum]
      simp only [cherryFormula, hk', hk'', and_self, ite_true]
      have he := cherryDenominator_prev n k h hkn
      field_simp [(cherryDenominator_pos n (k - 1)).ne', (cherryDenominator_pos (n + 1) k).ne']
      linear_combination -cherryNumerator n * he
    · have he : k = 2 := by omega
      subst k
      norm_num [cherryFormula]
  have hcoeff : b =
      ((n + 1 - 2 * k : ℕ) : ℝ) * ((n + 2 * k - 3 : ℕ) : ℝ) +
        4 * (k : ℝ) * ((k : ℝ) - 2) := by
    unfold b
    rw [Nat.cast_sub hkn, Nat.cast_sub (by omega : 3 ≤ n + 2 * k)]
    push_cast
    ring
  apply mul_left_cancel₀ hb.ne'
  calc
    b * cherryFormula (n + 1) k =
        (cherryFormula (n + 1) k * ((n + 1 - 2 * k : ℕ) : ℝ)) * ((n + 2 * k - 3 : ℕ) : ℝ) +
          cherryFormula (n + 1) k * (4 * (k : ℝ) * ((k : ℝ) - 2)) := by rw [hcoeff]; ring
    _ = _ := by rw [← hstay, ← hinc]; ring

private theorem treeCount_eq_formula {X : Type} (S : Finset X) (hS : 3 ≤ S.card) (k : ℕ) :
    (treeCount S k : ℝ) = cherryFormula (S.card + 1) k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp at hS
  | @insert a S ha ih =>
    by_cases hs : 2 ≤ k ∧ 2 * k ≤ (insert a S).card + 1
    · by_cases hb : (insert a S).card = 3
      · have he : k = 2 := by omega
        subst k
        rw [treeCount_base hb, hb]
        norm_num [cherryFormula, cherryNumerator, cherryDenominator, Nat.factorial]
      · have hc := Finset.card_insert_of_notMem ha
        have hl : 3 ≤ S.card := by omega
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        rw [treeCount_step S a ha hl j, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ih hl, ih hl, hc]
        rw [cherryFormula_step (S.card + 1) (j + 1) (by omega) hs.1 (by omega)]
        rw [show S.card + 2 * (j + 1) - 2 = (S.card + 1) + 2 * (j + 1) - 3 by omega,
          show (S.card + 1) + 2 - 2 * (j + 1) = S.card + 1 - 2 * j by omega,
          Nat.add_sub_cancel]
    · rw [treeCount_eq_zero hS k (by omega)]
      simp [cherryFormula, hs]

private theorem unrooted_count_eq_formula (n k : ℕ) (hn : 4 ≤ n) :
    (Nat.card (classesWith n (· = k)) : ℝ) = cherryFormula n k := by
  let a : Fin n := ⟨0, by omega⟩
  have hcard : (Finset.univ.erase a).card + 1 = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [unrooted_treeCount n hn a, treeCount_eq_formula _ (by omega), hcard]

private theorem cherryFormula_ratio (n k : ℕ) (hk : 2 ≤ k) (hkn : 2 * (k + 1) ≤ n) :
    cherryFormula n (k + 1) * (4 * ((k : ℝ) + 1) * ((k : ℝ) - 1)) =
      cherryFormula n k * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1)) := by
  obtain ⟨m, hmdef⟩ : ∃ m, n - 2 * (k + 1) = m := ⟨_, rfl⟩
  have he : n - 2 * k = m + 1 + 1 := by omega
  have hm : (m : ℝ) + 2 = (n : ℝ) - 2 * k := by
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) he
    rw [Nat.cast_sub (by omega : 2 * k ≤ n)] at hcast
    push_cast at hcast
    linarith
  have hpow : (4 : ℝ) ^ k = 4 ^ (k - 1) * 4 := by
    calc
      (4 : ℝ) ^ k = 4 ^ (k - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = _ := pow_succ _ _
  have hden : cherryDenominator n (k + 1) *
        (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1)) =
      cherryDenominator n k * (4 * ((k : ℝ) + 1) * ((k : ℝ) - 1)) := by
    unfold cherryDenominator
    rw [hmdef, he, factorial_cast_succ (m + 1), factorial_cast_succ m,
      show k + 1 - 2 = k - 1 by omega, Nat.add_sub_cancel, factorial_cast_succ k,
      factorial_cast_pred (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega, hpow]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hm, Nat.cast_add, Nat.cast_one]
    ring
  simp only [cherryFormula, show 2 ≤ k + 1 by omega, hk, hkn, show 2 * k ≤ n by omega,
    and_self, ite_true]
  field_simp [(cherryDenominator_pos n k).ne', (cherryDenominator_pos n (k + 1)).ne']
  linear_combination -(cherryNumerator n) * hden

private theorem cherryFormula_strictLogConcave (n k : ℕ) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    cherryFormula n (k - 1) * cherryFormula n (k + 1) < cherryFormula n k ^ 2 := by
  have hp := cherryFormula_pos n k hk hkn
  by_cases hlo : 3 ≤ k
  · by_cases hhi : 2 * (k + 1) ≤ n
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hlo
      have hn' : (2 : ℝ) * ((k : ℝ) + 1) ≤ n := by exact_mod_cast hhi
      let x : ℝ := (n : ℝ) - 2 * k
      let a : ℝ := (x + 2) * (x + 1)
      let b : ℝ := 4 * k * ((k : ℝ) - 2)
      let c : ℝ := x * (x - 1)
      let d : ℝ := 4 * ((k : ℝ) + 1) * ((k : ℝ) - 1)
      have hx : 2 ≤ x := by unfold x; linarith
      have ha : 0 < a := by unfold a; exact mul_pos (by linarith) (by linarith)
      have hb : 0 < b := by unfold b; exact mul_pos (by positivity) (by linarith)
      have hd : 0 < d := by unfold d; exact mul_pos (by positivity) (by linarith)
      have hca : c < a := by unfold c a; nlinarith
      have hbd : b ≤ d := by unfold b d; nlinarith
      have hleft : cherryFormula n (k - 1) * a = cherryFormula n k * b := by
        have he := cherryFormula_ratio n (k - 1) (by omega) (by omega)
        have hcast := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
        rw [show k - 1 + 1 = k by omega, hcast, Nat.cast_one] at he
        unfold a b x
        linear_combination -he
      have hright : cherryFormula n (k + 1) * d = cherryFormula n k * c :=
        cherryFormula_ratio n k hk hhi
      apply (mul_lt_mul_iff_of_pos_right (mul_pos ha hd)).mp
      calc
        (cherryFormula n (k - 1) * cherryFormula n (k + 1)) * (a * d) =
            (cherryFormula n (k - 1) * a) * (cherryFormula n (k + 1) * d) := by ring
        _ = cherryFormula n k ^ 2 * (c * b) := by rw [hleft, hright]; ring
        _ < cherryFormula n k ^ 2 * (a * d) :=
          mul_lt_mul_of_pos_left
            ((mul_lt_mul_of_pos_right hca hb).trans_le (mul_le_mul_of_nonneg_left hbd ha.le))
            (pow_pos hp 2)
    · have he : cherryFormula n (k + 1) = 0 := by simp [cherryFormula, hhi]
      rw [he, mul_zero]
      exact pow_pos hp 2
  · have he : cherryFormula n (k - 1) = 0 := by
      simp [cherryFormula, show ¬ 2 ≤ k - 1 by omega]
    rw [he, zero_mul]
    exact pow_pos hp 2

/-- **Strict log-concavity of the PDA cherry law** (Choi, Thompson and Wu,
Theorem 7, Eq. (54)). For `n ≥ 4` and `2 ≤ k ≤ n / 2` the uniform cherry
probability mass function satisfies `P(Bₙ = k)² > P(Bₙ = k-1) P(Bₙ = k+1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 7, Eq. (54). -/
public theorem uniformProb_cherryCount_strictLogConcave (n k : ℕ) (hn : 4 ≤ n)
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    uniformProb n (· = k - 1) * uniformProb n (· = k + 1) <
      uniformProb n (· = k) ^ 2
    := by
  have hd : 0 < (Nat.card (TreeClass n) : ℝ) := by
    rw [nat_card_unrootedBinaryTree n (by omega)]
    exact_mod_cast Nat.doubleFactorial_pos (2 * n - 5)
  simp only [uniformProb, unrooted_count_eq_formula n _ hn, div_mul_div_comm, pow_two]
  exact div_lt_div_of_pos_right
    (by simpa only [pow_two] using cherryFormula_strictLogConcave n k hk hkn) (mul_pos hd hd)

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
