/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Defs

/-!
# The path metric of a binary tree as a sum over its edges

Each edge of a rooted or unrooted binary tree is recorded with the leaf labels on one side and
its length. The length of the path between two leaves is the total length of the edges that
separate them, and the depth of a leaf below the root of a rooted tree is the total length of
the edges above it. As a consequence, for a quartet `ab|cd` the four-point identity
`d(a,c) + d(b,d) = d(a,b) + d(c,d) + 2 m` holds with `m` the total length of the edges that
separate `{a, b}` from `{c, d}`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- The edges of a rooted binary tree below its root, each recorded as the set of leaf labels
below the edge together with the length of the edge. -/
def rtreeEdges : RTree X → List (Finset X × ℝ)
  | .leaf _ => []
  | .node a l b r =>
    (rtreeLeafset l, a) :: (rtreeLeafset r, b) :: (rtreeEdges l ++ rtreeEdges r)

/-- **Weighted sides of an unrooted tree.** The edges of an unrooted binary tree, root edge first,
each recorded as the set of leaf labels on one side together with the length of the edge. -/
def utreeEdges (T : UTree X) : List (Finset X × ℝ) :=
  (rtreeLeafset T.left, T.len) :: (rtreeEdges T.left ++ rtreeEdges T.right)

/- The total length of the edges in `E` that have `x` on their recorded side. -/
def edgeSumMem (E : List (Finset X × ℝ)) (x : X) : ℝ :=
  (E.map fun e => if x ∈ e.1 then e.2 else 0).sum

/-- **Side distance.** The total length of the edges in `E` that separate `x` and `y`. -/
def edgeDist (E : List (Finset X × ℝ)) (x y : X) : ℝ :=
  (E.map fun e => if (x ∈ e.1 ↔ y ∈ e.1) then 0 else e.2).sum

theorem mem_rtreeLeafset {t : RTree X} {x : X} :
    x ∈ rtreeLeafset t ↔ x ∈ t.leaves.map Prod.fst := by
  simp [rtreeLeafset]

/- The recorded side of every edge of a rooted tree consists of its leaf labels. -/
theorem subset_of_mem_rtreeEdges {t : RTree X} {e : Finset X × ℝ} (he : e ∈ rtreeEdges t) :
    e.1 ⊆ rtreeLeafset t := by
  induction t with
  | leaf _ => simp [rtreeEdges] at he
  | node a l b r ihl ihr =>
    have hsub : ∀ {s : RTree X}, s = l ∨ s = r → rtreeLeafset s ⊆ rtreeLeafset (.node a l b r) := by
      rintro s (rfl | rfl) x hx
      · rw [mem_rtreeLeafset] at hx ⊢
        rw [leaves_node_map_fst]
        exact List.mem_append_left _ hx
      · rw [mem_rtreeLeafset] at hx ⊢
        rw [leaves_node_map_fst]
        exact List.mem_append_right _ hx
    simp only [rtreeEdges, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · exact hsub (Or.inl rfl)
    · exact hsub (Or.inr rfl)
    · exact (ihl he).trans (hsub (Or.inl rfl))
    · exact (ihr he).trans (hsub (Or.inr rfl))

theorem edgeSumMem_append (E F : List (Finset X × ℝ)) (x : X) :
    edgeSumMem (E ++ F) x = edgeSumMem E x + edgeSumMem F x := by
  simp [edgeSumMem]

theorem edgeDist_append (E F : List (Finset X × ℝ)) (x y : X) :
    edgeDist (E ++ F) x y = edgeDist E x y + edgeDist F x y := by
  simp [edgeDist]

theorem edgeSumMem_eq_zero_of_notMem {E : List (Finset X × ℝ)} {x : X}
    (h : ∀ e ∈ E, x ∉ e.1) : edgeSumMem E x = 0 := by
  unfold edgeSumMem
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  simp [h e he]

theorem edgeDist_eq_edgeSumMem_of_notMem {E : List (Finset X × ℝ)} {x y : X}
    (h : ∀ e ∈ E, y ∉ e.1) : edgeDist E x y = edgeSumMem E x := by
  unfold edgeDist edgeSumMem
  congr 1
  refine List.map_congr_left fun e he => ?_
  by_cases hx : x ∈ e.1 <;> simp [hx, h e he]

theorem edgeDist_comm (E : List (Finset X × ℝ)) (x y : X) : edgeDist E x y = edgeDist E y x := by
  unfold edgeDist
  congr 1
  refine List.map_congr_left fun e _ => ?_
  by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;> simp [hx, hy]

/- **Depth of a leaf as a sum over edges.** In a rooted tree with distinct leaf labels, the
distance `d` from the root to the leaf labelled `x` is the total length of the edges with `x`
below them. -/
theorem eq_edgeSumMem_of_mem_leaves {t : RTree X} (hnd : (t.leaves.map Prod.fst).Nodup)
    {x : X} {d : ℝ} {k : ℕ} (hx : (x, d, k) ∈ t.leaves) : d = edgeSumMem (rtreeEdges t) x := by
  induction t generalizing x d k with
  | leaf y =>
    simp only [RTree.leaves, List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp [edgeSumMem, rtreeEdges]
  | node a l b r ihl ihr =>
    rw [leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    simp only [RTree.leaves, List.mem_append, List.mem_map, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨x', d', k'⟩, hmem, rfl, rfl, rfl⟩ | ⟨⟨x', d', k'⟩, hmem, rfl, rfl, rfl⟩
    · have hxl : x' ∈ rtreeLeafset l := mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      have hxr : x' ∉ rtreeLeafset r := fun h =>
        hdisj _ (mem_rtreeLeafset.mp hxl) _ (mem_rtreeLeafset.mp h) rfl
      rw [rtreeEdges, edgeSumMem, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ← edgeSumMem, edgeSumMem_append, ← ihl hndl hmem,
        edgeSumMem_eq_zero_of_notMem fun e he h => hxr (subset_of_mem_rtreeEdges he h)]
      simp [hxl, hxr]
      ring
    · have hxr : x' ∈ rtreeLeafset r := mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      have hxl : x' ∉ rtreeLeafset l := fun h =>
        hdisj _ (mem_rtreeLeafset.mp h) _ (mem_rtreeLeafset.mp hxr) rfl
      rw [rtreeEdges, edgeSumMem, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ← edgeSumMem, edgeSumMem_append, ← ihr hndr hmem,
        edgeSumMem_eq_zero_of_notMem fun e he h => hxl (subset_of_mem_rtreeEdges he h)]
      simp [hxl, hxr]
      ring

/- **Path length in a rooted tree as a sum over edges.** In a rooted tree with distinct leaf
labels, the length `d` of the path between two leaves is the total length of the edges that
separate them. -/
theorem eq_edgeDist_of_mem_pairs {t : RTree X} (hnd : (t.leaves.map Prod.fst).Nodup)
    {x y : X} {d : ℝ} {k : ℕ} (hp : (x, y, d, k) ∈ t.pairs) : d = edgeDist (rtreeEdges t) x y := by
  induction t generalizing x y d k with
  | leaf _ => simp [RTree.pairs] at hp
  | node a l b r ihl ihr =>
    have hnd' := hnd
    rw [leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    have hnotl : ∀ z, z ∈ rtreeLeafset r → z ∉ rtreeLeafset l := fun z hr hl =>
      hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq] at hp
    rw [rtreeEdges, edgeDist, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ← edgeDist, edgeDist_append]
    rcases hp with (hp | hp) | ⟨⟨x', dl, kl⟩, hx, ⟨y', dr, kr⟩, hy, rfl, rfl, rfl, -⟩
    · obtain ⟨hxl, hyl⟩ := mem_leaves_of_mem_pairs hp
      rw [← mem_rtreeLeafset] at hxl hyl
      have hxr : x ∉ rtreeLeafset r := fun h => hnotl x h hxl
      have hyr : y ∉ rtreeLeafset r := fun h => hnotl y h hyl
      have hEr : ∀ e ∈ rtreeEdges r, y ∉ e.1 := fun e he h => hyr (subset_of_mem_rtreeEdges he h)
      have hEr' : ∀ e ∈ rtreeEdges r, x ∉ e.1 := fun e he h => hxr (subset_of_mem_rtreeEdges he h)
      rw [← ihl hndl hp, edgeDist_eq_edgeSumMem_of_notMem hEr, edgeSumMem_eq_zero_of_notMem hEr']
      simp [hxl, hyl, hxr, hyr]
    · obtain ⟨hxr, hyr⟩ := mem_leaves_of_mem_pairs hp
      rw [← mem_rtreeLeafset] at hxr hyr
      have hxl := hnotl x hxr
      have hyl := hnotl y hyr
      have hEl : ∀ e ∈ rtreeEdges l, y ∉ e.1 := fun e he h => hyl (subset_of_mem_rtreeEdges he h)
      have hEl' : ∀ e ∈ rtreeEdges l, x ∉ e.1 := fun e he h => hxl (subset_of_mem_rtreeEdges he h)
      rw [← ihr hndr hp, edgeDist_eq_edgeSumMem_of_notMem hEl, edgeSumMem_eq_zero_of_notMem hEl']
      simp [hxl, hyl, hxr, hyr]
    · have hxl : x' ∈ rtreeLeafset l := mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, hx, rfl⟩)
      have hyr : y' ∈ rtreeLeafset r := mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, hy, rfl⟩)
      have hyl := hnotl y' hyr
      have hxr : x' ∉ rtreeLeafset r := fun h => hnotl x' h hxl
      have hEl : ∀ e ∈ rtreeEdges l, y' ∉ e.1 := fun e he h => hyl (subset_of_mem_rtreeEdges he h)
      have hEr : ∀ e ∈ rtreeEdges r, x' ∉ e.1 := fun e he h => hxr (subset_of_mem_rtreeEdges he h)
      rw [edgeDist_eq_edgeSumMem_of_notMem hEl, edgeDist_comm (rtreeEdges r),
        edgeDist_eq_edgeSumMem_of_notMem hEr, ← eq_edgeSumMem_of_mem_leaves hndl hx,
        ← eq_edgeSumMem_of_mem_leaves hndr hy]
      simp [hxl, hyl, hxr, hyr]
      ring

/- **Path length in an unrooted tree as a sum over edges.** In an unrooted tree with distinct
leaf labels, the length `d` of the path between two leaves is the total length of the edges
that separate them. -/
theorem eq_edgeDist_of_mem_utree_pairs {T : UTree X} (hnd : T.labels.Nodup) {x y : X} {d : ℝ}
    {k : ℕ} (hp : (x, y, d, k) ∈ T.pairs) : d = edgeDist (utreeEdges T) x y := by
  rw [UTree.labels, List.nodup_append] at hnd
  obtain ⟨hndl, hndr, hdisj⟩ := hnd
  have hnotl : ∀ z, z ∈ rtreeLeafset T.right → z ∉ rtreeLeafset T.left := fun z hr hl =>
    hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  simp only [UTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
  rw [utreeEdges, edgeDist, List.map_cons, List.sum_cons, ← edgeDist, edgeDist_append]
  rcases hp with (hp | hp) | ⟨⟨x', dl, kl⟩, hx, ⟨y', dr, kr⟩, hy, rfl, rfl, rfl, -⟩
  · obtain ⟨hxl, hyl⟩ := mem_leaves_of_mem_pairs hp
    rw [← mem_rtreeLeafset] at hxl hyl
    have hxr := fun h => hnotl x h hxl
    have hyr := fun h => hnotl y h hyl
    have hEr : ∀ e ∈ rtreeEdges T.right, y ∉ e.1 :=
      fun e he h => hyr (subset_of_mem_rtreeEdges he h)
    have hEr' : ∀ e ∈ rtreeEdges T.right, x ∉ e.1 :=
      fun e he h => hxr (subset_of_mem_rtreeEdges he h)
    rw [← eq_edgeDist_of_mem_pairs hndl hp, edgeDist_eq_edgeSumMem_of_notMem hEr,
      edgeSumMem_eq_zero_of_notMem hEr']
    simp [hxl, hyl]
  · obtain ⟨hxr, hyr⟩ := mem_leaves_of_mem_pairs hp
    rw [← mem_rtreeLeafset] at hxr hyr
    have hxl := hnotl x hxr
    have hyl := hnotl y hyr
    have hEl : ∀ e ∈ rtreeEdges T.left, y ∉ e.1 :=
      fun e he h => hyl (subset_of_mem_rtreeEdges he h)
    have hEl' : ∀ e ∈ rtreeEdges T.left, x ∉ e.1 :=
      fun e he h => hxl (subset_of_mem_rtreeEdges he h)
    rw [← eq_edgeDist_of_mem_pairs hndr hp, edgeDist_eq_edgeSumMem_of_notMem hEl,
      edgeSumMem_eq_zero_of_notMem hEl']
    simp [hxl, hyl]
  · have hxl : x' ∈ rtreeLeafset T.left := mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, hx, rfl⟩)
    have hyr : y' ∈ rtreeLeafset T.right :=
      mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, hy, rfl⟩)
    have hyl := hnotl y' hyr
    have hxr : x' ∉ rtreeLeafset T.right := fun h => hnotl x' h hxl
    have hEl : ∀ e ∈ rtreeEdges T.left, y' ∉ e.1 :=
      fun e he h => hyl (subset_of_mem_rtreeEdges he h)
    have hEr : ∀ e ∈ rtreeEdges T.right, x' ∉ e.1 :=
      fun e he h => hxr (subset_of_mem_rtreeEdges he h)
    rw [edgeDist_eq_edgeSumMem_of_notMem hEl, edgeDist_comm (rtreeEdges T.right),
      edgeDist_eq_edgeSumMem_of_notMem hEr, ← eq_edgeSumMem_of_mem_leaves hndl hx,
      ← eq_edgeSumMem_of_mem_leaves hndr hy]
    simp [hxl, hyl]
    ring

/-! ### The edge sides of a tree form a laminar family -/

omit [DecidableEq X] in
/- Two finite sets are nested or disjoint. -/
def NestedOrDisjoint (C D : Finset X) : Prop := C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

omit [DecidableEq X] in
theorem NestedOrDisjoint.symm {C D : Finset X} (h : NestedOrDisjoint C D) :
    NestedOrDisjoint D C := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

/- The sides of the edges of a rooted tree with distinct leaf labels, together with the whole
leaf set, are pairwise nested or disjoint. -/
theorem nestedOrDisjoint_rtreeEdges {t : RTree X} (hnd : (t.leaves.map Prod.fst).Nodup) :
    ∀ e ∈ (rtreeLeafset t, (0 : ℝ)) :: rtreeEdges t,
      ∀ e' ∈ (rtreeLeafset t, (0 : ℝ)) :: rtreeEdges t, NestedOrDisjoint e.1 e'.1 := by
  induction t with
  | leaf x =>
    intro e he e' he'
    simp only [rtreeEdges, List.mem_singleton] at he he'
    subst he he'
    exact Or.inl subset_rfl
  | node a l b r ihl ihr =>
    rw [leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    have hLR : Disjoint (rtreeLeafset l) (rtreeLeafset r) := by
      rw [Finset.disjoint_left]
      intro x hl hr
      exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
    have hlsub : rtreeLeafset l ⊆ rtreeLeafset (.node a l b r) := fun x hx => by
      rw [mem_rtreeLeafset, leaves_node_map_fst]
      exact List.mem_append_left _ (mem_rtreeLeafset.mp hx)
    have hrsub : rtreeLeafset r ⊆ rtreeLeafset (.node a l b r) := fun x hx => by
      rw [mem_rtreeLeafset, leaves_node_map_fst]
      exact List.mem_append_right _ (mem_rtreeLeafset.mp hx)
    -- every listed side lies in the whole leaf set, and sides from `l` and `r` are separated
    have hside : ∀ e ∈ (rtreeLeafset (.node a l b r), (0 : ℝ)) :: rtreeEdges (.node a l b r),
        e.1 = rtreeLeafset (.node a l b r) ∨
          (e ∈ (rtreeLeafset l, (0 : ℝ)) :: rtreeEdges l ∨
            ∃ e₀ ∈ (rtreeLeafset l, (0 : ℝ)) :: rtreeEdges l, e.1 = e₀.1) ∨
          (∃ e₀ ∈ (rtreeLeafset r, (0 : ℝ)) :: rtreeEdges r, e.1 = e₀.1) := by
      intro e he
      simp only [rtreeEdges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | rfl | rfl | he | he
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr ⟨_, List.mem_cons_self, rfl⟩))
      · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩))
      · exact Or.inr (Or.inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩)
    have hsubl : ∀ e₀ ∈ (rtreeLeafset l, (0 : ℝ)) :: rtreeEdges l, e₀.1 ⊆ rtreeLeafset l := by
      intro e₀ he₀
      rcases List.mem_cons.mp he₀ with rfl | he₀
      · exact subset_rfl
      · exact subset_of_mem_rtreeEdges he₀
    have hsubr : ∀ e₀ ∈ (rtreeLeafset r, (0 : ℝ)) :: rtreeEdges r, e₀.1 ⊆ rtreeLeafset r := by
      intro e₀ he₀
      rcases List.mem_cons.mp he₀ with rfl | he₀
      · exact subset_rfl
      · exact subset_of_mem_rtreeEdges he₀
    have hsubAll : ∀ e ∈ (rtreeLeafset (.node a l b r), (0 : ℝ)) :: rtreeEdges (.node a l b r),
        e.1 ⊆ rtreeLeafset (.node a l b r) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact subset_rfl
      · exact subset_of_mem_rtreeEdges he
    intro e he e' he'
    rcases hside e he with h1 | (h1 | ⟨e₀, he₀, h1⟩) | ⟨e₀, he₀, h1⟩
    · rw [h1]; exact Or.inr (Or.inl (hsubAll e' he'))
    all_goals
      rcases hside e' he' with h2 | (h2 | ⟨e₁, he₁, h2⟩) | ⟨e₁, he₁, h2⟩
    all_goals try (rw [h2]; exact Or.inl (hsubAll e he))
    · exact ihl hndl e h1 e' h2
    · rw [h2]; exact ihl hndl e h1 e₁ he₁
    · rw [h2]
      exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hsubl e h1)
        (Finset.disjoint_of_subset_right (hsubr e₁ he₁) hLR)))
    · rw [h1]; exact ihl hndl e₀ he₀ e' h2
    · rw [h1, h2]; exact ihl hndl e₀ he₀ e₁ he₁
    · rw [h1, h2]
      exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hsubl e₀ he₀)
        (Finset.disjoint_of_subset_right (hsubr e₁ he₁) hLR)))
    · rw [h1]
      exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hsubr e₀ he₀)
        (Finset.disjoint_of_subset_right (hsubl e' h2) hLR.symm)))
    · rw [h1, h2]
      exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hsubr e₀ he₀)
        (Finset.disjoint_of_subset_right (hsubl e₁ he₁) hLR.symm)))
    · rw [h1, h2]; exact ihr hndr e₀ he₀ e₁ he₁

/- The sides of the edges of an unrooted tree with distinct leaf labels are pairwise nested or
disjoint. -/
theorem nestedOrDisjoint_utreeEdges {T : UTree X} (hnd : T.labels.Nodup) :
    ∀ e ∈ utreeEdges T, ∀ e' ∈ utreeEdges T, NestedOrDisjoint e.1 e'.1 := by
  rw [UTree.labels, List.nodup_append] at hnd
  obtain ⟨hndl, hndr, hdisj⟩ := hnd
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro x hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have hl := nestedOrDisjoint_rtreeEdges hndl
  have hr := nestedOrDisjoint_rtreeEdges hndr
  have hsubl : ∀ e ∈ (rtreeLeafset T.left, (0 : ℝ)) :: rtreeEdges T.left,
      e.1 ⊆ rtreeLeafset T.left := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact subset_rfl
    · exact subset_of_mem_rtreeEdges he
  have hsubr : ∀ e ∈ rtreeEdges T.right, e.1 ⊆ rtreeLeafset T.right :=
    fun e he => subset_of_mem_rtreeEdges he
  have hcls : ∀ e ∈ utreeEdges T, (∃ e₀ ∈ (rtreeLeafset T.left, (0 : ℝ)) :: rtreeEdges T.left,
      e.1 = e₀.1) ∨ e ∈ rtreeEdges T.right := by
    intro e he
    simp only [utreeEdges, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
    · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, rfl⟩
    · exact Or.inr he
  intro e he e' he'
  rcases hcls e he with ⟨e₀, he₀, h1⟩ | h1 <;> rcases hcls e' he' with ⟨e₁, he₁, h2⟩ | h2
  · rw [h1, h2]; exact hl e₀ he₀ e₁ he₁
  · rw [h1]
    exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hsubl e₀ he₀)
      (Finset.disjoint_of_subset_right (hsubr e' h2) hLR)))
  · rw [h2]
    exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hsubr e h1)
      (Finset.disjoint_of_subset_right (hsubl e₁ he₁) hLR.symm)))
  · exact hr e (List.mem_cons_of_mem _ h1) e' (List.mem_cons_of_mem _ h2)

/-! ### Quartets and the four-point identity -/

/-- **Quartet separation by a side.** The side `C` separates `{a, b}` from `{c, d}`. -/
def SepQuartet (C : Finset X) (a b c d : X) : Prop :=
  (a ∈ C ↔ b ∈ C) ∧ (c ∈ C ↔ d ∈ C) ∧ ¬(a ∈ C ↔ c ∈ C)

instance (C : Finset X) (a b c d : X) : Decidable (SepQuartet C a b c d) := by
  unfold SepQuartet; infer_instance

/-- **Separating length of a quartet.** The total length of the edges in `E` that separate
`{a, b}` from `{c, d}`. -/
def sepLen (E : List (Finset X × ℝ)) (a b c d : X) : ℝ :=
  (E.map fun e => if SepQuartet e.1 a b c d then e.2 else 0).sum

/-- **Four-point identity.** For any list of weighted sides,
`d(a,c) + d(b,d) = d(a,b) + d(c,d) + 2 m(ab|cd) - 2 m(ac|bd)`, where `m(xy|zw)` is the total
length of the sides separating `{x, y}` from `{z, w}`. Derived here. -/
theorem fourPoint (E : List (Finset X × ℝ)) (a b c d : X) :
    edgeDist E a c + edgeDist E b d =
      edgeDist E a b + edgeDist E c d + 2 * sepLen E a b c d - 2 * sepLen E a c b d := by
  have helem : ∀ e : Finset X × ℝ,
      ((if a ∈ e.1 ↔ c ∈ e.1 then 0 else e.2) + (if b ∈ e.1 ↔ d ∈ e.1 then 0 else e.2) : ℝ) =
        (if a ∈ e.1 ↔ b ∈ e.1 then 0 else e.2) + (if c ∈ e.1 ↔ d ∈ e.1 then 0 else e.2) +
          2 * (if SepQuartet e.1 a b c d then e.2 else 0) -
          2 * (if SepQuartet e.1 a c b d then e.2 else 0) := by
    intro e
    by_cases ha : a ∈ e.1 <;> by_cases hb : b ∈ e.1 <;> by_cases hc : c ∈ e.1 <;>
      by_cases hd : d ∈ e.1 <;> simp [SepQuartet, ha, hb, hc, hd] <;> ring
  induction E with
  | nil => simp [edgeDist, sepLen]
  | cons e E ih =>
    simp only [edgeDist, sepLen, List.map_cons, List.sum_cons] at ih ⊢
    linarith [helem e]

omit [DecidableEq X] in
/- In a family of pairwise nested or disjoint sides, no side separates `{a, c}` from `{b, d}`
once some side separates `{a, b}` from `{c, d}`. -/
theorem not_sepQuartet_of_nestedOrDisjoint {C D : Finset X} {a b c d : X}
    (hC : SepQuartet C a b c d) (hCD : NestedOrDisjoint C D) : ¬SepQuartet D a c b d := by
  intro hD
  obtain ⟨hab, hcd, hac⟩ := hC
  obtain ⟨hac', hbd', hab'⟩ := hD
  have hC2 : (a ∈ C ∧ b ∈ C) ∨ (c ∈ C ∧ d ∈ C) := by
    by_cases ha : a ∈ C
    · exact Or.inl ⟨ha, hab.mp ha⟩
    · have hc : c ∈ C := by
        by_contra hc; exact hac ⟨fun h => absurd h ha, fun h => absurd h hc⟩
      exact Or.inr ⟨hc, hcd.mp hc⟩
  have hD2 : (a ∈ D ∧ c ∈ D) ∨ (b ∈ D ∧ d ∈ D) := by
    by_cases ha : a ∈ D
    · exact Or.inl ⟨ha, hac'.mp ha⟩
    · have hb : b ∈ D := by
        by_contra hb; exact hab' ⟨fun h => absurd h ha, fun h => absurd h hb⟩
      exact Or.inr ⟨hb, hbd'.mp hb⟩
  rcases hCD with h | h | h
  · rcases hC2 with ⟨ha, hb⟩ | ⟨hc, hd⟩
    · exact hab' ⟨fun _ => h hb, fun _ => h ha⟩
    · exact hab' ⟨fun _ => hbd'.mpr (h hd), fun _ => hac'.mpr (h hc)⟩
  · rcases hD2 with ⟨ha, hc⟩ | ⟨hb, hd⟩
    · exact hac ⟨fun _ => h hc, fun _ => h ha⟩
    · exact hac ⟨fun _ => hcd.mpr (h hd), fun _ => hab.mpr (h hb)⟩
  · rw [Finset.disjoint_left] at h
    rcases hC2 with ⟨ha, hb⟩ | ⟨hc, hd⟩ <;> rcases hD2 with ⟨ha', hc'⟩ | ⟨hb', hd'⟩
    · exact h ha ha'
    · exact h hb hb'
    · exact h hc hc'
    · exact h hd hd'

/-! ### Every four leaves of a binary tree are resolved by some edge -/

theorem rtreeLeafset_node (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) :
    rtreeLeafset (.node a l b r) = rtreeLeafset l ∪ rtreeLeafset r := by
  simp [rtreeLeafset, leaves_node_map_fst, List.toFinset_append]

/- How many of `a`, `b`, `c`, `d` lie in `S`. -/
def quartetCount (S : Finset X) (a b c d : X) : ℕ :=
  (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0) +
    (if d ∈ S then 1 else 0)

theorem quartetCount_union {S S' : Finset X} (h : Disjoint S S') (a b c d : X) :
    quartetCount (S ∪ S') a b c d = quartetCount S a b c d + quartetCount S' a b c d := by
  rw [Finset.disjoint_left] at h
  have key : ∀ x : X, ((if x ∈ S ∪ S' then 1 else 0) : ℕ) =
      (if x ∈ S then 1 else 0) + (if x ∈ S' then 1 else 0) := by
    intro x
    by_cases hx : x ∈ S
    · simp [hx, h hx]
    · by_cases hx' : x ∈ S' <;> simp [hx, hx']
  simp only [quartetCount, key]
  ring

theorem quartetCount_singleton_le {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : X) : quartetCount {x} a b c d ≤ 1 := by
  unfold quartetCount
  by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases hc : c = x <;> by_cases hd : d = x <;>
    simp_all

/- In a rooted tree with distinct leaf labels that has at least three of four distinct labels
`a`, `b`, `c`, `d` among its leaves, some edge has exactly two of them below it. -/
theorem exists_mem_rtreeEdges_quartetCount_eq_two {t : RTree X}
    (hnd : (t.leaves.map Prod.fst).Nodup) {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h3 : 3 ≤ quartetCount (rtreeLeafset t) a b c d) :
    ∃ e ∈ rtreeEdges t, quartetCount e.1 a b c d = 2 := by
  induction t with
  | leaf x =>
    have := quartetCount_singleton_le hab hac had hbc hbd hcd x
    simp only [rtreeLeafset, RTree.leaves, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq] at h3
    omega
  | node a' l b' r ihl ihr =>
    rw [leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    have hLR : Disjoint (rtreeLeafset l) (rtreeLeafset r) := by
      rw [Finset.disjoint_left]
      intro x hl hr
      exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
    rw [rtreeLeafset_node, quartetCount_union hLR] at h3
    by_cases hl2 : quartetCount (rtreeLeafset l) a b c d = 2
    · exact ⟨(rtreeLeafset l, a'), by simp [rtreeEdges], hl2⟩
    by_cases hr2 : quartetCount (rtreeLeafset r) a b c d = 2
    · exact ⟨(rtreeLeafset r, b'), by simp [rtreeEdges], hr2⟩
    by_cases hl3 : 3 ≤ quartetCount (rtreeLeafset l) a b c d
    · obtain ⟨e, he, he2⟩ := ihl hndl hl3
      exact ⟨e, by simp [rtreeEdges, he], he2⟩
    by_cases hr3 : 3 ≤ quartetCount (rtreeLeafset r) a b c d
    · obtain ⟨e, he, he2⟩ := ihr hndr hr3
      exact ⟨e, by simp [rtreeEdges, he], he2⟩
    omega

/- A side containing exactly two of four labels separates them in one of the three ways. -/
theorem sepQuartet_of_quartetCount_eq_two {C : Finset X} {a b c d : X}
    (h : quartetCount C a b c d = 2) :
    SepQuartet C a b c d ∨ SepQuartet C a c b d ∨ SepQuartet C a d b c := by
  unfold quartetCount at h
  unfold SepQuartet
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> by_cases hc : c ∈ C <;>
    by_cases hd : d ∈ C <;> simp [ha, hb, hc, hd] at h ⊢

theorem mem_labels_iff {T : UTree X} {x : X} :
    x ∈ T.labels ↔ x ∈ rtreeLeafset T.left ∪ rtreeLeafset T.right := by
  simp [UTree.labels, mem_rtreeLeafset]

/- **Every quartet is resolved.** In an unrooted tree with distinct leaf labels, for any four
distinct leaf labels `a`, `b`, `c`, `d`, some edge separates them in one of the three ways
`ab|cd`, `ac|bd` or `ad|bc`. -/
theorem exists_sepQuartet {T : UTree X} (hnd : T.labels.Nodup) {a b c d : X}
    (ha : a ∈ T.labels) (hb : b ∈ T.labels) (hc : c ∈ T.labels) (hd : d ∈ T.labels)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e ∈ utreeEdges T,
      SepQuartet e.1 a b c d ∨ SepQuartet e.1 a c b d ∨ SepQuartet e.1 a d b c := by
  have hnd' := hnd
  rw [UTree.labels, List.nodup_append] at hnd'
  obtain ⟨hndl, hndr, hdisj⟩ := hnd'
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro x hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have h4 : quartetCount (rtreeLeafset T.left ∪ rtreeLeafset T.right) a b c d = 4 := by
    rw [mem_labels_iff] at ha hb hc hd
    simp [quartetCount, ha, hb, hc, hd]
  rw [quartetCount_union hLR] at h4
  have key : ∃ e ∈ utreeEdges T, quartetCount e.1 a b c d = 2 := by
    by_cases hl2 : quartetCount (rtreeLeafset T.left) a b c d = 2
    · exact ⟨(rtreeLeafset T.left, T.len), by simp [utreeEdges], hl2⟩
    by_cases hl3 : 3 ≤ quartetCount (rtreeLeafset T.left) a b c d
    · obtain ⟨e, he, he2⟩ :=
        exists_mem_rtreeEdges_quartetCount_eq_two hndl hab hac had hbc hbd hcd hl3
      exact ⟨e, by simp [utreeEdges, he], he2⟩
    · obtain ⟨e, he, he2⟩ :=
        exists_mem_rtreeEdges_quartetCount_eq_two hndr hab hac had hbc hbd hcd (by omega)
      exact ⟨e, by simp [utreeEdges, he], he2⟩
  obtain ⟨e, he, he2⟩ := key
  exact ⟨e, he, sepQuartet_of_quartetCount_eq_two he2⟩

/-! ### The correlation gap on a resolved quartet -/

theorem sepLen_ge {E : List (Finset X × ℝ)} (hpos : ∀ e ∈ E, 0 ≤ e.2) {a b c d : X}
    {e₀ : Finset X × ℝ} (he₀ : e₀ ∈ E) (hsep : SepQuartet e₀.1 a b c d) :
    e₀.2 ≤ sepLen E a b c d := by
  unfold sepLen
  refine List.single_le_sum (fun v hv => ?_) _ (List.mem_map.mpr ⟨e₀, he₀, by simp [hsep]⟩)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  split_ifs
  · exact hpos e he
  · exact le_rfl

theorem sepLen_eq_zero {E : List (Finset X × ℝ)} {a b c d : X}
    (h : ∀ e ∈ E, ¬SepQuartet e.1 a b c d) : sepLen E a b c d = 0 := by
  unfold sepLen
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  simp [h e he]

/- **Correlation gap.** For a list of weighted sides that are pairwise nested or disjoint and
have nonnegative weights, if the side of `e₀ ∈ E` separates `{a, b}` from `{c, d}`, then with
`ρ(x, y) = e^{-d(x, y)}`,
`ρ(a,b) ρ(c,d) - ρ(a,c) ρ(b,d) ≥ e^{-(d(a,b) + d(c,d))} (1 - e^{-2 w(e₀)})`. -/
theorem corr_gap {E : List (Finset X × ℝ)}
    (hlam : ∀ e ∈ E, ∀ e' ∈ E, NestedOrDisjoint e.1 e'.1) (hpos : ∀ e ∈ E, 0 ≤ e.2)
    {a b c d : X} {e₀ : Finset X × ℝ} (he₀ : e₀ ∈ E) (hsep : SepQuartet e₀.1 a b c d) :
    Real.exp (-(edgeDist E a b + edgeDist E c d)) * (1 - Real.exp (-2 * e₀.2)) ≤
      Real.exp (-edgeDist E a b) * Real.exp (-edgeDist E c d) -
        Real.exp (-edgeDist E a c) * Real.exp (-edgeDist E b d) := by
  have h0 : sepLen E a c b d = 0 :=
    sepLen_eq_zero fun e he => not_sepQuartet_of_nestedOrDisjoint hsep (hlam e₀ he₀ e he)
  have hm := sepLen_ge hpos he₀ hsep
  have h4 := fourPoint E a b c d
  rw [h0] at h4
  have e1 : Real.exp (-edgeDist E a b) * Real.exp (-edgeDist E c d) =
      Real.exp (-(edgeDist E a b + edgeDist E c d)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-edgeDist E a c) * Real.exp (-edgeDist E b d) =
      Real.exp (-(edgeDist E a b + edgeDist E c d)) * Real.exp (-2 * sepLen E a b c d) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
  rw [e1, e2]
  have hexp : Real.exp (-2 * sepLen E a b c d) ≤ Real.exp (-2 * e₀.2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpos' := Real.exp_pos (-(edgeDist E a b + edgeDist E c d))
  nlinarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
