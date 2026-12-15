/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.TreeMetric

/-!
# The sides of the edges of a binary tree

For an unrooted binary tree with distinct leaf labels, each edge splits the label set `L` into
two sides. The side set of the tree collects both sides of every edge. It is closed under
complement in `L`, any two of its members are compatible, it contains every singleton, and for
a phylogeny it is the split set `utreeSplitSet`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/-- **Label set.** The leaf labels of an unrooted tree, as a finite set. -/
def labelSet (T : UTree X) : Finset X := T.labels.toFinset

/-- **Side set.** Both sides `C` and `L \ C` of every edge of an unrooted tree, `L` its label
set. -/
def sideSet (T : UTree X) : Finset (Finset X) :=
  ((utreeEdges T).map Prod.fst).toFinset ∪ ((utreeEdges T).map fun e => labelSet T \ e.1).toFinset

theorem mem_sideSet {T : UTree X} {S : Finset X} :
    S ∈ sideSet T ↔ ∃ e ∈ utreeEdges T, S = e.1 ∨ S = labelSet T \ e.1 := by
  simp only [sideSet, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

theorem mem_labelSet {T : UTree X} {x : X} : x ∈ labelSet T ↔ x ∈ T.labels := by
  simp [labelSet]

theorem rtreeLeafset_subset_labelSet_left (T : UTree X) : rtreeLeafset T.left ⊆ labelSet T := by
  intro x hx
  rw [mem_labelSet, UTree.labels]
  exact List.mem_append_left _ (mem_rtreeLeafset.mp hx)

theorem rtreeLeafset_subset_labelSet_right (T : UTree X) : rtreeLeafset T.right ⊆ labelSet T := by
  intro x hx
  rw [mem_labelSet, UTree.labels]
  exact List.mem_append_right _ (mem_rtreeLeafset.mp hx)

/- The recorded side of every edge of an unrooted tree consists of its leaf labels. -/
theorem subset_labelSet_of_mem_utreeEdges {T : UTree X} {e : Finset X × ℝ}
    (he : e ∈ utreeEdges T) : e.1 ⊆ labelSet T := by
  simp only [utreeEdges, List.mem_cons, List.mem_append] at he
  rcases he with rfl | he | he
  · exact rtreeLeafset_subset_labelSet_left T
  · exact (subset_of_mem_rtreeEdges he).trans (rtreeLeafset_subset_labelSet_left T)
  · exact (subset_of_mem_rtreeEdges he).trans (rtreeLeafset_subset_labelSet_right T)

theorem subset_labelSet_of_mem_sideSet {T : UTree X} {S : Finset X} (hS : S ∈ sideSet T) :
    S ⊆ labelSet T := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_sideSet.mp hS
  · exact subset_labelSet_of_mem_utreeEdges he
  · exact Finset.sdiff_subset

/- The side set is closed under complement in the label set. -/
theorem sdiff_mem_sideSet {T : UTree X} {S : Finset X} (hS : S ∈ sideSet T) :
    labelSet T \ S ∈ sideSet T := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_sideSet.mp hS
  · exact mem_sideSet.mpr ⟨e, he, Or.inr rfl⟩
  · refine mem_sideSet.mpr ⟨e, he, Or.inl ?_⟩
    exact Finset.sdiff_sdiff_eq_self (subset_labelSet_of_mem_utreeEdges he)

/- Two subsets `A`, `B` of `L` are compatible: one of `A ∩ B`, `A \ B`, `B \ A`,
`L \ (A ∪ B)` is empty. -/
def Compatible (L A B : Finset X) : Prop := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ L ⊆ A ∪ B

theorem Compatible.symm {L A B : Finset X} (h : Compatible L A B) : Compatible L B A := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (by rwa [Finset.union_comm])))

theorem Compatible.sdiff_left {L A B : Finset X} (hB : B ⊆ L)
    (h : Compatible L A B) : Compatible L (L \ A) B := by
  rcases h with h | h | h | h
  · -- `A ∩ B = ∅`, so `B ⊆ L \ A`
    exact Or.inr (Or.inr (Or.inl fun x hx => Finset.mem_sdiff.mpr
      ⟨hB hx, fun hxA => Finset.disjoint_left.mp h hxA hx⟩))
  · -- `A ⊆ B`, so `L ⊆ (L \ A) ∪ B`
    refine Or.inr (Or.inr (Or.inr fun x hx => ?_))
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_right _ (h hxA)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
  · -- `B ⊆ A`, so `L \ A` and `B` are disjoint
    exact Or.inl (Finset.disjoint_left.mpr fun x hx hxB => (Finset.mem_sdiff.mp hx).2 (h hxB))
  · -- `L ⊆ A ∪ B`, so `L \ A ⊆ B`
    refine Or.inr (Or.inl fun x hx => ?_)
    obtain ⟨hxL, hxA⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (h hxL) with h' | h'
    · exact absurd h' hxA
    · exact h'

theorem compatible_of_nestedOrDisjoint {L A B : Finset X} (h : NestedOrDisjoint A B) :
    Compatible L A B := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h

/- **Any two sides of a tree are compatible.** -/
theorem compatible_of_mem_sideSet {T : UTree X} (hnd : T.labels.Nodup) {A B : Finset X}
    (hA : A ∈ sideSet T) (hB : B ∈ sideSet T) : Compatible (labelSet T) A B := by
  obtain ⟨e, he, hA'⟩ := mem_sideSet.mp hA
  obtain ⟨e', he', hB'⟩ := mem_sideSet.mp hB
  have h0 : Compatible (labelSet T) e.1 e'.1 :=
    compatible_of_nestedOrDisjoint (nestedOrDisjoint_utreeEdges hnd e he e' he')
  have hs := subset_labelSet_of_mem_utreeEdges he
  have hs' := subset_labelSet_of_mem_utreeEdges he'
  rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
  · exact h0
  · exact (h0.symm.sdiff_left hs).symm
  · exact h0.sdiff_left hs'
  · exact ((h0.sdiff_left hs').symm.sdiff_left Finset.sdiff_subset).symm

/-! ### The split set of a phylogeny -/

theorem mem_rtreeClusters_iff {t : RTree X} {C : Finset X} :
    C ∈ rtreeClusters t ↔ C = rtreeLeafset t ∨ ∃ e ∈ rtreeEdges t, C = e.1 := by
  induction t with
  | leaf x => simp [rtreeClusters, rtreeEdges, rtreeLeafset, RTree.leaves]
  | node a l b r ihl ihr =>
    simp only [rtreeClusters, List.mem_cons, List.mem_append, ihl, ihr, rtreeLeafset_node,
      rtreeEdges]
    constructor
    · rintro (h | (h | ⟨e, he, h⟩) | (h | ⟨e, he, h⟩))
      · exact Or.inl h
      · exact Or.inr ⟨_, Or.inl rfl, h⟩
      · exact Or.inr ⟨e, Or.inr (Or.inr (Or.inl he)), h⟩
      · exact Or.inr ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact Or.inr ⟨e, Or.inr (Or.inr (Or.inr he)), h⟩
    · rintro (h | ⟨e, (rfl | rfl | he | he), h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr ⟨e, he, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e, he, h⟩))

theorem labelSet_eq_univ {n : ℕ} {T : UTree (Fin n)} (hT : IsPhylogeny T) :
    labelSet T = Finset.univ :=
  Finset.eq_univ_of_forall fun x => mem_labelSet.mpr (hT.2 x)

theorem rtreeLeafset_right_eq {n : ℕ} {T : UTree (Fin n)} (hT : IsPhylogeny T) :
    rtreeLeafset T.right = (rtreeLeafset T.left)ᶜ := by
  have hnd := hT.1
  rw [UTree.labels, List.nodup_append] at hnd
  obtain ⟨-, -, hdisj⟩ := hnd
  ext x
  simp only [Finset.mem_compl]
  constructor
  · intro hr hl
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  · intro hl
    have hx := hT.2 x
    rw [UTree.labels, List.mem_append] at hx
    rcases hx with hx | hx
    · exact absurd (mem_rtreeLeafset.mpr hx) hl
    · exact mem_rtreeLeafset.mpr hx

/- **The split set of a phylogeny is its side set.** -/
theorem utreeSplitSet_eq_sideSet {n : ℕ} {T : UTree (Fin n)} (hT : IsPhylogeny T) :
    utreeSplitSet T = sideSet T := by
  ext S
  rw [mem_sideSet, labelSet_eq_univ hT]
  simp only [utreeSplitSet, List.mem_toFinset, List.mem_flatMap, List.mem_append,
    mem_rtreeClusters_iff, List.mem_cons, List.not_mem_nil, or_false]
  have hR := rtreeLeafset_right_eq hT
  constructor
  · rintro ⟨C, (hC | ⟨e, he, hC⟩) | (hC | ⟨e, he, hC⟩), hS⟩
    · exact ⟨_, List.mem_cons_self, by
        rcases hS with rfl | rfl
        · exact Or.inl hC
        · exact Or.inr (by rw [hC, Finset.compl_eq_univ_sdiff])⟩
    · exact ⟨e, by simp [utreeEdges, he], by
        rcases hS with rfl | rfl
        · exact Or.inl hC
        · exact Or.inr (by rw [hC, Finset.compl_eq_univ_sdiff])⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rcases hS with rfl | rfl
      · exact Or.inr (by rw [hC, hR, Finset.compl_eq_univ_sdiff])
      · exact Or.inl (by rw [hC, hR, compl_compl])
    · exact ⟨e, by simp [utreeEdges, he], by
        rcases hS with rfl | rfl
        · exact Or.inl hC
        · exact Or.inr (by rw [hC, Finset.compl_eq_univ_sdiff])⟩
  · rintro ⟨e, he, hS⟩
    simp only [utreeEdges, List.mem_cons, List.mem_append] at he
    have hS' : S = e.1 ∨ S = e.1ᶜ := by
      rcases hS with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, Finset.compl_eq_univ_sdiff])
    rcases he with rfl | he | he
    · exact ⟨_, Or.inl (Or.inl rfl), hS'⟩
    · exact ⟨e.1, Or.inl (Or.inr ⟨e, he, rfl⟩), hS'⟩
    · exact ⟨e.1, Or.inr (Or.inr ⟨e, he, rfl⟩), hS'⟩

/-! ### Singletons are sides -/

theorem exists_mem_rtreeEdges_singleton {t : RTree X} {x : X} (hx : x ∈ t.leaves.map Prod.fst)
    (ht : ∀ y, t ≠ .leaf y) : ∃ e ∈ rtreeEdges t, e.1 = {x} := by
  induction t with
  | leaf y => exact absurd rfl (ht y)
  | node a l b r ihl ihr =>
    rw [leaves_node_map_fst, List.mem_append] at hx
    rcases hx with hx | hx
    · by_cases hl : ∃ y, l = .leaf y
      · obtain ⟨y, rfl⟩ := hl
        simp only [RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hx
        subst hx
        exact ⟨(rtreeLeafset (RTree.leaf x), a), by simp [rtreeEdges],
          by simp [rtreeLeafset, RTree.leaves]⟩
      · push Not at hl
        obtain ⟨e, he, he1⟩ := ihl hx hl
        exact ⟨e, by simp [rtreeEdges, he], he1⟩
    · by_cases hr : ∃ y, r = .leaf y
      · obtain ⟨y, rfl⟩ := hr
        simp only [RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hx
        subst hx
        exact ⟨(rtreeLeafset (RTree.leaf x), b), by simp [rtreeEdges],
          by simp [rtreeLeafset, RTree.leaves]⟩
      · push Not at hr
        obtain ⟨e, he, he1⟩ := ihr hx hr
        exact ⟨e, by simp [rtreeEdges, he], he1⟩

/- **Every label is a side on its own.** In an unrooted tree with distinct leaf labels, the
singleton of every label is a side. -/
theorem singleton_mem_sideSet {T : UTree X} (hnd : T.labels.Nodup) {x : X}
    (hx : x ∈ labelSet T) : ({x} : Finset X) ∈ sideSet T := by
  rw [mem_labelSet, UTree.labels, List.mem_append] at hx
  rcases hx with hx | hx
  · by_cases hl : ∃ y, T.left = .leaf y
    · obtain ⟨y, hy⟩ := hl
      rw [hy] at hx
      simp only [RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      refine mem_sideSet.mpr ⟨_, List.mem_cons_self, Or.inl ?_⟩
      simp [hy, rtreeLeafset, RTree.leaves]
    · push Not at hl
      obtain ⟨e, he, he1⟩ := exists_mem_rtreeEdges_singleton hx hl
      exact mem_sideSet.mpr ⟨e, by simp [utreeEdges, he], Or.inl he1.symm⟩
  · by_cases hr : ∃ y, T.right = .leaf y
    · obtain ⟨y, hy⟩ := hr
      rw [hy] at hx
      simp only [RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      refine mem_sideSet.mpr ⟨_, List.mem_cons_self, Or.inr ?_⟩
      -- the left side is everything but `x`
      rw [UTree.labels, List.nodup_append] at hnd
      obtain ⟨-, -, hdisj⟩ := hnd
      ext z
      simp only [Finset.mem_singleton, Finset.mem_sdiff, mem_labelSet, UTree.labels,
        List.mem_append, mem_rtreeLeafset]
      constructor
      · rintro rfl
        refine ⟨Or.inr (by simp [hy, RTree.leaves]), fun hz => ?_⟩
        exact hdisj _ hz _ (by simp [hy, RTree.leaves]) rfl
      · rintro ⟨hz | hz, hz'⟩
        · exact absurd hz hz'
        · simpa [hy, RTree.leaves] using hz
    · push Not at hr
      obtain ⟨e, he, he1⟩ := exists_mem_rtreeEdges_singleton hx hr
      exact mem_sideSet.mpr ⟨e, by simp [utreeEdges, he], Or.inl he1.symm⟩

/-! ### Counting sides -/

theorem rtreeLeafset_nonempty (t : RTree X) : (rtreeLeafset t).Nonempty := by
  induction t with
  | leaf x => exact ⟨x, by simp [rtreeLeafset, RTree.leaves]⟩
  | node a l b r ihl _ =>
    obtain ⟨x, hx⟩ := ihl
    exact ⟨x, by rw [rtreeLeafset_node]; exact Finset.mem_union_left _ hx⟩

theorem length_rtreeEdges (t : RTree X) : (rtreeEdges t).length = 2 * (t.leaves.length - 1) := by
  induction t with
  | leaf _ => simp [rtreeEdges, RTree.leaves]
  | node a l b r ihl ihr =>
    have hl : 0 < l.leaves.length := by
      have := rtreeLeafset_nonempty l
      obtain ⟨x, hx⟩ := this
      have := mem_rtreeLeafset.mp hx
      exact List.length_pos_of_mem (List.mem_map.mp this).choose_spec.1
    have hr : 0 < r.leaves.length := by
      obtain ⟨x, hx⟩ := rtreeLeafset_nonempty r
      exact List.length_pos_of_mem (List.mem_map.mp (mem_rtreeLeafset.mp hx)).choose_spec.1
    simp only [rtreeEdges, List.length_cons, List.length_append, ihl, ihr, RTree.leaves,
      List.length_map]
    omega

/- In a rooted tree with distinct leaf labels, the sides of its edges are distinct, nonempty
and proper subsets of its leaf set. -/
theorem rtreeEdges_sides_props {t : RTree X} (hnd : (t.leaves.map Prod.fst).Nodup) :
    ((rtreeEdges t).map Prod.fst).Nodup ∧
      ∀ e ∈ rtreeEdges t, e.1.Nonempty ∧ e.1 ⊂ rtreeLeafset t := by
  induction t with
  | leaf _ => simp [rtreeEdges]
  | node a l b r ihl ihr =>
    rw [leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    obtain ⟨hl1, hl2⟩ := ihl hndl
    obtain ⟨hr1, hr2⟩ := ihr hndr
    have hLR : Disjoint (rtreeLeafset l) (rtreeLeafset r) := by
      rw [Finset.disjoint_left]
      intro x hl hr
      exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
    have nel := rtreeLeafset_nonempty l
    have ner := rtreeLeafset_nonempty r
    -- a nonempty subset of `rtreeLeafset l` is not a subset of `rtreeLeafset r`
    have sep : ∀ C : Finset X, C.Nonempty → C ⊆ rtreeLeafset l → ¬C ⊆ rtreeLeafset r := by
      intro C ⟨x, hx⟩ hl hr
      exact Finset.disjoint_left.mp hLR (hl hx) (hr hx)
    have hsub_l : ∀ e ∈ rtreeEdges l, e.1 ⊆ rtreeLeafset l := fun e he => (hl2 e he).2.subset
    have hsub_r : ∀ e ∈ rtreeEdges r, e.1 ⊆ rtreeLeafset r := fun e he => (hr2 e he).2.subset
    have hlt : rtreeLeafset l ⊂ rtreeLeafset (.node a l b r) := by
      rw [rtreeLeafset_node]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h => ?_⟩
      obtain ⟨y, hy⟩ := ner
      have : y ∈ rtreeLeafset l := h ▸ Finset.mem_union_right _ hy
      exact Finset.disjoint_left.mp hLR this hy
    have hrt : rtreeLeafset r ⊂ rtreeLeafset (.node a l b r) := by
      rw [rtreeLeafset_node]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h => ?_⟩
      obtain ⟨y, hy⟩ := nel
      have : y ∈ rtreeLeafset r := h ▸ Finset.mem_union_left _ hy
      exact Finset.disjoint_left.mp hLR hy this
    refine ⟨?_, ?_⟩
    · simp only [rtreeEdges, List.map_cons, List.map_append, List.nodup_cons, List.mem_cons,
        List.mem_append, List.mem_map]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | ⟨e, he, h⟩ | ⟨e, he, h⟩)
        · exact sep _ nel subset_rfl (h ▸ subset_rfl)
        · exact (hl2 e he).2.ne h
        · exact sep _ nel subset_rfl (h ▸ hsub_r e he)
      · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
        · exact sep _ (hl2 e he).1 (hsub_l e he) (h ▸ subset_rfl)
        · exact (hr2 e he).2.ne h
      · rw [List.nodup_append]
        refine ⟨hl1, hr1, ?_⟩
        intro C hC D hD hCD
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hD
        exact sep _ (hl2 e he).1 (hsub_l e he) (hCD ▸ hsub_r e' he')
    · intro e he
      simp only [rtreeEdges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | rfl | he | he
      · exact ⟨nel, hlt⟩
      · exact ⟨ner, hrt⟩
      · exact ⟨(hl2 e he).1, (hl2 e he).2.trans hlt⟩
      · exact ⟨(hr2 e he).1, (hr2 e he).2.trans hrt⟩

theorem labelSet_eq_union (T : UTree X) :
    labelSet T = rtreeLeafset T.left ∪ rtreeLeafset T.right := by
  ext x; simp [labelSet, UTree.labels, mem_rtreeLeafset]

/- **Number of sides.** An unrooted tree with `n` distinct leaf labels has `2 (2n - 3)`
sides. This uses that every `UTree` is binary: each `RTree.node` has exactly two children, so a
tree with `n` leaves has `2n - 3` edges (`length_rtreeEdges`), and with distinct labels the sides
of distinct edges are distinct and never complementary. -/
theorem card_sideSet {T : UTree X} (hnd : T.labels.Nodup) :
    (sideSet T).card = 2 * (2 * T.labels.length - 3) := by
  have hnd' := hnd
  rw [UTree.labels, List.nodup_append] at hnd'
  obtain ⟨hndl, hndr, hdisj⟩ := hnd'
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro x hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  obtain ⟨hl1, hl2⟩ := rtreeEdges_sides_props hndl
  obtain ⟨hr1, hr2⟩ := rtreeEdges_sides_props hndr
  set Ll := rtreeLeafset T.left
  set Lr := rtreeLeafset T.right
  have nel := rtreeLeafset_nonempty T.left
  have ner := rtreeLeafset_nonempty T.right
  have hL : labelSet T = Ll ∪ Lr := labelSet_eq_union T
  -- classify the sides
  have cls : ∀ e ∈ utreeEdges T, e.1 = Ll ∨ e.1 ⊂ Ll ∨ e.1 ⊂ Lr := by
    intro e he
    simp only [utreeEdges, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hl2 e he).2)
    · exact Or.inr (Or.inr (hr2 e he).2)
  have notsubLr : ∀ C : Finset X, C.Nonempty → C ⊆ Ll → ¬C ⊆ Lr := by
    intro C ⟨x, hx⟩ h1 h2; exact Finset.disjoint_left.mp hLR (h1 hx) (h2 hx)
  have ne_edges : ∀ e ∈ utreeEdges T, e.1.Nonempty := by
    intro e he
    rcases cls e he with h | h | h
    · rw [h]; exact nel
    · simp only [utreeEdges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact nel
      · exact (hl2 e he).1
      · exact (hr2 e he).1
    · simp only [utreeEdges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact nel
      · exact (hl2 e he).1
      · exact (hr2 e he).1
  -- the sides are distinct
  have hA : ((utreeEdges T).map Prod.fst).Nodup := by
    simp only [utreeEdges, List.map_cons, List.map_append, List.nodup_cons, List.mem_append,
      List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
      · exact (hl2 e he).2.ne h
      · exact notsubLr _ nel subset_rfl (h ▸ (hr2 e he).2.subset)
    · rw [List.nodup_append]
      refine ⟨hl1, hr1, ?_⟩
      intro C hC D hD hCD
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hD
      exact notsubLr _ (hl2 e he).1 (hl2 e he).2.subset (hCD ▸ (hr2 e' he').2.subset)
  -- no side is the complement of a side
  have hdis : ∀ e ∈ utreeEdges T, ∀ e' ∈ utreeEdges T, e.1 ≠ labelSet T \ e'.1 := by
    intro e he e' he' heq
    rw [hL] at heq
    rcases cls e' he' with h' | h' | h'
    · -- complement is `Lr`
      have hc : (Ll ∪ Lr) \ e'.1 = Lr := by
        rw [h', Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hLR.symm]
      rw [hc] at heq
      rcases cls e he with h | h | h
      · have h2 : Ll = Lr := h.symm.trans heq
        exact notsubLr _ nel subset_rfl (subset_of_eq h2)
      · exact notsubLr _ (ne_edges e he) h.subset (subset_of_eq heq)
      · exact h.ne heq
    · -- complement contains `Lr` and a point of `Ll`
      obtain ⟨y, hyL, hyD⟩ := Finset.exists_of_ssubset h'
      have hLr_sub : Lr ⊆ e.1 := by
        rw [heq]; intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, fun hxD => ?_⟩
        exact Finset.disjoint_left.mp hLR (h'.subset hxD) hx
      have hy : y ∈ e.1 := by
        rw [heq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hyL, hyD⟩
      rcases cls e he with h | h | h
      · exact notsubLr _ ner (h ▸ hLr_sub) subset_rfl
      · exact notsubLr _ ner (hLr_sub.trans h.subset) subset_rfl
      · exact Finset.disjoint_left.mp hLR hyL (h.subset hy)
    · -- complement contains `Ll` and a point of `Lr`
      obtain ⟨y, hyL, hyD⟩ := Finset.exists_of_ssubset h'
      have hLl_sub : Ll ⊆ e.1 := by
        rw [heq]; intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx, fun hxD => ?_⟩
        exact Finset.disjoint_left.mp hLR hx (h'.subset hxD)
      have hy : y ∈ e.1 := by
        rw [heq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hyL, hyD⟩
      rcases cls e he with h | h | h
      · exact Finset.disjoint_left.mp hLR (h ▸ hy) hyL
      · exact Finset.disjoint_left.mp hLR (h.subset hy) hyL
      · exact notsubLr _ nel subset_rfl (hLl_sub.trans h.subset)
  -- complements are distinct
  have hB : ((utreeEdges T).map fun e => labelSet T \ e.1).Nodup := by
    have hmap : (utreeEdges T).map (fun e => labelSet T \ e.1) =
        ((utreeEdges T).map Prod.fst).map (fun C => labelSet T \ C) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    refine hA.map_on fun C hC D hD hCD => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hD
    have h1 := subset_labelSet_of_mem_utreeEdges he
    have h2 := subset_labelSet_of_mem_utreeEdges he'
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2]
    exact congrArg (labelSet T \ ·) hCD
  have hAB : (((utreeEdges T).map Prod.fst) ++
      ((utreeEdges T).map fun e => labelSet T \ e.1)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hA, hB, ?_⟩
    intro C hC D hD hCD
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hD
    exact hdis e he e' he' hCD
  have hlen : (utreeEdges T).length = 2 * T.labels.length - 3 := by
    have hl := length_rtreeEdges T.left
    have hr := length_rtreeEdges T.right
    have pl : 0 < T.left.leaves.length := by
      obtain ⟨x, hx⟩ := nel
      exact List.length_pos_of_mem (List.mem_map.mp (mem_rtreeLeafset.mp hx)).choose_spec.1
    have pr : 0 < T.right.leaves.length := by
      obtain ⟨x, hx⟩ := ner
      exact List.length_pos_of_mem (List.mem_map.mp (mem_rtreeLeafset.mp hx)).choose_spec.1
    simp only [utreeEdges, List.length_cons, List.length_append, hl, hr, UTree.labels,
      List.length_map]
    omega
  have : sideSet T = (((utreeEdges T).map Prod.fst) ++
      ((utreeEdges T).map fun e => labelSet T \ e.1)).toFinset := by
    simp [sideSet, List.toFinset_append]
  rw [this, List.toFinset_card_of_nodup hAB, List.length_append, List.length_map,
    List.length_map, hlen]
  ring

/-! ### Quartets displayed through sides -/

/-- **Displayed quartet.** `T` displays the quartet `ab|cd`: some side separates `{a, b}` from
`{c, d}`. -/
def Displays (T : UTree X) (a b c d : X) : Prop := ∃ S ∈ sideSet T, SepQuartet S a b c d

theorem sepQuartet_sdiff_iff {L A : Finset X} {a b c d : X} (ha : a ∈ L) (hb : b ∈ L)
    (hc : c ∈ L) (hd : d ∈ L) : SepQuartet (L \ A) a b c d ↔ SepQuartet A a b c d := by
  unfold SepQuartet
  simp only [Finset.mem_sdiff, ha, hb, hc, hd, true_and]
  tauto

/- In a compatible pair of subsets of `L`, if one separates `{a, b}` from `{c, d}` (all in
`L`), the other does not separate `{a, c}` from `{b, d}`. -/
theorem not_sepQuartet_of_compatible {L A B : Finset X} {a b c d : X} (ha : a ∈ L) (hb : b ∈ L)
    (hc : c ∈ L) (hd : d ∈ L) (hAB : Compatible L A B) (hA : SepQuartet A a b c d) :
    ¬SepQuartet B a c b d := by
  rcases hAB with h | h | h | h
  · exact not_sepQuartet_of_nestedOrDisjoint hA (Or.inr (Or.inr h))
  · exact not_sepQuartet_of_nestedOrDisjoint hA (Or.inl h)
  · exact not_sepQuartet_of_nestedOrDisjoint hA (Or.inr (Or.inl h))
  · have hA' : SepQuartet (L \ A) a b c d := (sepQuartet_sdiff_iff ha hb hc hd).mpr hA
    refine not_sepQuartet_of_nestedOrDisjoint hA' (Or.inl fun x hx => ?_)
    obtain ⟨hxL, hxA⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (h hxL) with h' | h'
    · exact absurd h' hxA
    · exact h'

/- Every side of an unrooted tree with distinct labels is a nonempty proper subset of its label
set. -/
theorem nonempty_ne_of_mem_sideSet {T : UTree X} (hnd : T.labels.Nodup) {S : Finset X}
    (hS : S ∈ sideSet T) : S.Nonempty ∧ S ≠ labelSet T := by
  have hnd' := hnd
  rw [UTree.labels, List.nodup_append] at hnd'
  obtain ⟨hndl, hndr, hdisj⟩ := hnd'
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro x hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have hL := labelSet_eq_union T
  have nel := rtreeLeafset_nonempty T.left
  have ner := rtreeLeafset_nonempty T.right
  -- every recorded side is nonempty and misses a nonempty part of the label set
  have key : ∀ e ∈ utreeEdges T, e.1.Nonempty ∧ ∃ y ∈ labelSet T, y ∉ e.1 := by
    intro e he
    simp only [utreeEdges, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · obtain ⟨y, hy⟩ := ner
      exact ⟨nel, y, hL ▸ Finset.mem_union_right _ hy,
        fun h => Finset.disjoint_left.mp hLR h hy⟩
    · obtain ⟨h1, h2⟩ := (rtreeEdges_sides_props hndl).2 e he
      obtain ⟨y, hy⟩ := ner
      exact ⟨h1, y, hL ▸ Finset.mem_union_right _ hy,
        fun h => Finset.disjoint_left.mp hLR (h2.subset h) hy⟩
    · obtain ⟨h1, h2⟩ := (rtreeEdges_sides_props hndr).2 e he
      obtain ⟨y, hy⟩ := nel
      exact ⟨h1, y, hL ▸ Finset.mem_union_left _ hy,
        fun h => Finset.disjoint_left.mp hLR hy (h2.subset h)⟩
  obtain ⟨e, he, rfl | rfl⟩ := mem_sideSet.mp hS
  · obtain ⟨hne, y, hy, hyn⟩ := key e he
    exact ⟨hne, fun h => hyn (h ▸ hy)⟩
  · obtain ⟨hne, y, hy, hyn⟩ := key e he
    refine ⟨⟨y, Finset.mem_sdiff.mpr ⟨hy, hyn⟩⟩, fun h => ?_⟩
    obtain ⟨w, hw⟩ := hne
    have hw' : w ∈ labelSet T := subset_labelSet_of_mem_utreeEdges he hw
    rw [← h] at hw'
    exact (Finset.mem_sdiff.mp hw').2 hw

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
