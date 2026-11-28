/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.PolygonalWorkspace
public import CSLibExt.Planning.MotionPlanning.VerticalCells

@[expose] public section

/-!
# Vertical decomposition, stage A1a: boundary and vertex walls

For a bounded polygonal workspace `W` (PolygonalWorkspace) in general position
(pairwise distinct vertex x-coordinates), the walls of LaValle's vertical
decomposition (Planning Algorithms, Sec. 6.2.2) are the nonempty maximal upward
and downward free extensions of the input vertices, stopping at the first
outer/hole boundary point. This module defines them index-free (`IsUpExt`,
`IsDownExt`), constructs them (`upExt`, `downExt` via `sSup`/`sInf`), and lists
them (`wallList`, at most two per vertex). Traps, exact cover and the count are
later stages.
-/

namespace Cslib.Planning.MotionPlanning.VerticalDecomposition

open Set
open PolygonalWorkspace VerticalCells

/-! ## Boundary of a workspace -/

/-- DEFINITIONAL: all directed edges of `W`: the outer cycle, then each hole cycle. -/
def edges (W : Workspace) : List (plane × plane) :=
  cyclicEdges W.outer.vertices ++ (W.holes.map fun h => cyclicEdges h.vertices).flatten

/-- DEFINITIONAL: the workspace boundary: union of the closed edge segments of
the outer chain and of every hole chain. -/
def boundary (W : Workspace) : Set plane :=
  {p | ∃ e ∈ edges W, p ∈ segment ℝ e.1 e.2}

/-- Auxiliary cyclic edges preserve length. -/
theorem length_cyclicEdgesAux (first : plane) (vs : List plane) :
    (cyclicEdgesAux first vs).length = vs.length := by
  induction vs with
  | nil => simp [cyclicEdgesAux]
  | cons v tl ih =>
    cases tl with
    | nil => simp [cyclicEdgesAux]
    | cons v₂ rest => simp [cyclicEdgesAux, ih]

theorem length_cyclicEdges (vs : List plane) : (cyclicEdges vs).length = vs.length := by
  cases vs with
  | nil => rfl
  | cons v rest => simp [cyclicEdges, length_cyclicEdgesAux]

/-- Mapping edge-count over holes agrees with mapping vertex-count. -/
theorem map_length_cyclicEdges (l : List Poly) :
    List.map (List.length ∘ fun h => cyclicEdges h.vertices) l
      = List.map (List.length ∘ Poly.vertices) l := by
  induction l with
  | nil => simp
  | cons h t ih => simp [Function.comp_apply, length_cyclicEdges h.vertices, ih]

theorem length_edges (W : Workspace) : (edges W).length = W.vertexCount := by
  simp only [edges, Workspace.vertexCount, vertexCountOf, List.length_append,
    List.length_flatten, List.map_map, length_cyclicEdges, map_length_cyclicEdges]

theorem length_allVertices (W : Workspace) : W.allVertices.length = W.vertexCount := by
  simp [Workspace.allVertices, Workspace.vertexCount, vertexCountOf, List.length_flatten]

/-- Endpoints of auxiliary cyclic edges lie among the vertices. -/
theorem mem_cyclicEdgesAux_endpoints (first : plane) (vs : List plane) (e : plane × plane)
    (he : e ∈ cyclicEdgesAux first vs) : e.1 ∈ vs ∧ e.2 ∈ first :: vs := by
  have aux : ∀ (vs : List plane) (first : plane) (e : plane × plane),
      e ∈ cyclicEdgesAux first vs → e.1 ∈ vs ∧ e.2 ∈ first :: vs := by
    intro vs
    induction vs with
    | nil =>
      intro first e he
      simp only [cyclicEdgesAux, List.mem_nil_iff] at he
    | cons v tl ih =>
      intro first e he
      cases tl with
      | nil =>
        simp only [cyclicEdgesAux, List.mem_cons, List.mem_nil_iff, or_false] at he
        obtain rfl := he
        exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inl rfl)⟩
      | cons v₂ rest =>
        simp only [cyclicEdgesAux, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons_of_mem first
            (List.mem_cons_of_mem v (List.mem_cons.mpr (Or.inl rfl)))⟩
        · obtain ⟨h1, h2⟩ := ih _ _ he
          refine ⟨List.mem_cons_of_mem v h1, ?_⟩
          rcases List.mem_cons.mp h2 with h2 | h2
          · rw [h2]
            exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons_of_mem first (List.mem_cons_of_mem v h2)
  exact aux vs first e he

/-- Endpoints of a cyclic edge lie among the vertices. -/
theorem mem_cyclicEdges_endpoints (vs : List plane) (e : plane × plane)
    (he : e ∈ cyclicEdges vs) : e.1 ∈ vs ∧ e.2 ∈ vs := by
  cases vs with
  | nil =>
    simp only [cyclicEdges, List.mem_nil_iff] at he
  | cons v rest =>
    simp only [cyclicEdges] at he
    obtain ⟨h1, h2⟩ := mem_cyclicEdgesAux_endpoints v (v :: rest) e he
    refine ⟨h1, ?_⟩
    rcases List.mem_cons.mp h2 with h2 | h2
    · rw [h2]
      exact List.mem_cons.mpr (Or.inl rfl)
    · exact h2

theorem mem_allVertices_of_mem_edges {W : Workspace} {e : plane × plane}
    (he : e ∈ edges W) : e.1 ∈ W.allVertices ∧ e.2 ∈ W.allVertices := by
  simp only [edges, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨h1, h2⟩ := mem_cyclicEdges_endpoints _ _ he
    exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
  · rw [List.mem_flatten] at he
    obtain ⟨l, hl, he⟩ := he
    rw [List.mem_map] at hl
    obtain ⟨h, hh, rfl⟩ := hl
    obtain ⟨h1, h2⟩ := mem_cyclicEdges_endpoints _ _ he
    have hmem : h.vertices ∈ W.holes.map Poly.vertices := List.mem_map_of_mem hh
    exact ⟨List.mem_append_right _ (List.mem_flatten_of_mem hmem h1),
      List.mem_append_right _ (List.mem_flatten_of_mem hmem h2)⟩

/-- First components of auxiliary cyclic edges recover the vertices. -/
theorem map_fst_cyclicEdgesAux (first : plane) (vs : List plane) :
    (cyclicEdgesAux first vs).map Prod.fst = vs := by
  induction vs with
  | nil => simp [cyclicEdgesAux]
  | cons v tl ih =>
    cases tl with
    | nil =>
      simp [cyclicEdgesAux]
    | cons v₂ rest =>
      simp [cyclicEdgesAux, ih]

/-- First components of cyclic edges recover the vertex list. -/
theorem map_fst_cyclicEdges (vs : List plane) :
    (cyclicEdges vs).map Prod.fst = vs := by
  cases vs with
  | nil => rfl
  | cons v rest => simp [cyclicEdges, map_fst_cyclicEdgesAux]

/-- Hole-cycle edges lie among the workspace edges. -/
theorem mem_edges_of_mem_hole {W : Workspace} {h : Poly} {e : plane × plane}
    (hh : h ∈ W.holes) (he : e ∈ cyclicEdges h.vertices) : e ∈ edges W := by
  have hm : cyclicEdges h.vertices ∈ W.holes.map (fun h => cyclicEdges h.vertices) :=
    List.mem_map_of_mem hh
  exact List.mem_append_right _ (List.mem_flatten_of_mem hm he)

theorem mem_boundary_of_mem_allVertices {W : Workspace} {v : plane}
    (hv : v ∈ W.allVertices) : v ∈ boundary W := by
  have key : ∀ vs : List plane, v ∈ vs → (∀ e ∈ cyclicEdges vs, e ∈ edges W) →
      v ∈ boundary W := by
    intro vs hmem hsub
    have hmap : v ∈ (cyclicEdges vs).map Prod.fst := by
      rw [map_fst_cyclicEdges]
      exact hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmap
    change ∃ e ∈ edges W, v ∈ segment ℝ e.1 e.2
    refine ⟨e, hsub e he, ?_⟩
    rw [← heq]
    exact left_mem_segment ℝ e.1 e.2
  simp only [Workspace.allVertices, List.mem_append] at hv
  rcases hv with hv | hv
  · exact key _ hv (fun e he => List.mem_append_left _ he)
  · rw [List.mem_flatten] at hv
    obtain ⟨l, hl, hmem⟩ := hv
    rw [List.mem_map] at hl
    obtain ⟨h, hh, rfl⟩ := hl
    exact key _ hmem (fun e he => mem_edges_of_mem_hole hh he)

/-- The boundary is the outer frontier plus the hole frontiers (via `Poly.boundary_eq`). -/
theorem boundary_eq (W : Workspace) :
    boundary W = frontier W.outer.region ∪ ⋃ h ∈ W.holes, frontier h.region := by
  have hsplit : boundary W
      = boundarySet W.outer.vertices ∪ ⋃ h ∈ W.holes, boundarySet h.vertices := by
    ext p
    constructor
    · intro hp
      rw [boundary, Set.mem_ofPred_eq] at hp
      obtain ⟨e, he, hp⟩ := hp
      rw [edges, List.mem_append] at he
      rw [Set.mem_union]
      rcases he with he | he
      · exact Or.inl ⟨e, he, hp⟩
      · rw [List.mem_flatten] at he
        obtain ⟨l, hl, he⟩ := he
        rw [List.mem_map] at hl
        obtain ⟨h, hh, rfl⟩ := hl
        simp only [Set.mem_iUnion]
        exact Or.inr ⟨h, hh, e, he, hp⟩
    · intro hp
      rw [Set.mem_union] at hp
      rcases hp with hp | hp
      · rw [boundarySet, Set.mem_ofPred_eq] at hp
        obtain ⟨e, he, hp⟩ := hp
        rw [boundary, Set.mem_ofPred_eq]
        exact ⟨e, List.mem_append_left _ he, hp⟩
      · simp only [Set.mem_iUnion, boundarySet, Set.mem_ofPred_eq] at hp
        obtain ⟨h, hh, e, he, hp⟩ := hp
        rw [boundary, Set.mem_ofPred_eq]
        exact ⟨e, mem_edges_of_mem_hole hh he, hp⟩
  rw [hsplit, ← W.outer.boundary_eq]
  congr 1
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨h, hh, hp⟩
    exact ⟨h, hh, by rw [h.boundary_eq]; exact hp⟩
  · rintro ⟨h, hh, hp⟩
    exact ⟨h, hh, by rw [h.boundary_eq] at hp; exact hp⟩

/-- Closed segments are compact (no pinned Mathlib name; image of `Icc 0 1`). -/
theorem isCompact_segment' (a b : plane) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image ℝ a b]
  apply IsCompact.image isCompact_Icc
  continuity

/-- A finite union of closed segments over a list is closed. -/
theorem isClosed_listUnion_segment (l : List (plane × plane)) :
    IsClosed {p | ∃ e ∈ l, p ∈ segment ℝ e.1 e.2} := by
  induction l with
  | nil =>
    have hempty : {p : plane | ∃ e ∈ ([] : List (plane × plane)),
        p ∈ segment ℝ e.1 e.2} = ∅ := by
      ext p
      simp
    rw [hempty]
    exact isClosed_empty
  | cons e l ih =>
    have hsplit : {p | ∃ e' ∈ e :: l, p ∈ segment ℝ e'.1 e'.2}
        = segment ℝ e.1 e.2 ∪ {p | ∃ e' ∈ l, p ∈ segment ℝ e'.1 e'.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
      constructor
      · rintro ⟨e', rfl | he', hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨e', he', hp⟩
      · rintro (hp | ⟨e', he', hp⟩)
        · exact ⟨e, Or.inl rfl, hp⟩
        · exact ⟨e', Or.inr he', hp⟩
    rw [hsplit]
    exact IsClosed.union (isCompact_segment' e.1 e.2).isClosed ih

theorem isClosed_boundary (W : Workspace) : IsClosed (boundary W) := by
  exact isClosed_listUnion_segment (edges W)

/-- A hole region lies in the hole union. -/
theorem subset_holeUnion_of_mem {l : List Poly} {h : Poly} (hh : h ∈ l) :
    h.region ⊆ holeUnion l := by
  revert hh
  induction l with
  | nil =>
    intro hh
    simp at hh
  | cons h' t ih =>
    intro hh
    rw [holeUnion_cons]
    rcases List.mem_cons.mp hh with rfl | hh
    · exact Set.subset_union_left
    · exact Set.Subset.trans (ih hh) Set.subset_union_right

/-- The hole union is disjoint from the free space. -/
theorem disjoint_holeUnion_freeSpace (W : Workspace) :
    Disjoint (holeUnion W.holes) W.freeSpace := by
  rw [Set.disjoint_left]
  intro x hx hxmem
  have hx' := (Set.mem_sdiff x).mp hxmem
  exact hx'.2 hx

theorem disjoint_boundary_freeSpace (W : Workspace) : Disjoint (boundary W) W.freeSpace := by
  rw [boundary_eq, Set.disjoint_union_left]
  constructor
  · have hsub : W.freeSpace ⊆ interior W.outer.region := Set.sdiff_subset
    exact Disjoint.mono_right hsub disjoint_interior_frontier.symm
  · simp only [Set.disjoint_iUnion_left]
    intro h hh
    have hsub2 : frontier h.region ⊆ holeUnion W.holes :=
      Set.Subset.trans h.closed_region.frontier_subset (subset_holeUnion_of_mem hh)
    exact Disjoint.mono_left hsub2 (disjoint_holeUnion_freeSpace W)

/-- Frontier of a hole union lies in the union of hole frontiers. -/
theorem frontier_holeUnion_subset (l : List Poly) :
    frontier (holeUnion l) ⊆ ⋃ h ∈ l, frontier h.region := by
  induction l with
  | nil =>
    rw [holeUnion_nil, frontier_empty]
    exact Set.empty_subset _
  | cons h t ih =>
    rw [holeUnion_cons]
    intro x hx
    have hx2 := frontier_union_subset _ _ hx
    rw [Set.mem_union] at hx2
    rcases hx2 with hx2 | hx2
    · simp only [Set.mem_iUnion]
      exact ⟨h, List.mem_cons.mpr (Or.inl rfl), Set.inter_subset_left hx2⟩
    · have hx3 := ih (Set.inter_subset_right hx2)
      simp only [Set.mem_iUnion] at hx3 ⊢
      obtain ⟨h', hh', hxm⟩ := hx3
      exact ⟨h', List.mem_cons_of_mem h hh', hxm⟩

theorem frontier_freeSpace_subset (W : Workspace) : frontier W.freeSpace ⊆ boundary W := by
  rw [boundary_eq]
  intro x hx
  have hsd : W.freeSpace = interior W.outer.region ∩ (holeUnion W.holes)ᶜ := by
    change interior W.outer.region \ holeUnion W.holes = _
    ext y
    simp [Set.mem_sdiff]
  rw [hsd] at hx
  have hx2 := frontier_inter_subset _ _ hx
  rw [Set.mem_union] at hx2
  rw [Set.mem_union]
  rcases hx2 with hx2 | hx2
  · exact Or.inl (frontier_interior_subset (Set.inter_subset_left hx2))
  · rw [frontier_compl] at hx2
    exact Or.inr (frontier_holeUnion_subset _ (Set.inter_subset_right hx2))

theorem isBounded_freeSpace (W : Workspace) : Bornology.IsBounded W.freeSpace := by
  exact W.outer.bounded.subset (Set.Subset.trans Set.sdiff_subset interior_subset)

/-- KEY (no Jordan theorem): `F` is clopen in the boundary complement, so a
preconnected set missing the boundary lies in `F` or misses it. -/
theorem preconnected_subset_freeSpace_or_disjoint {W : Workspace} {S : Set plane}
    (hS : IsPreconnected S) (hB : Disjoint S (boundary W)) :
    S ⊆ W.freeSpace ∨ Disjoint S W.freeSpace := by
  have hSsubU : ∀ x : plane, x ∈ S → x ∉ boundary W :=
    fun x hx hbx => (Set.disjoint_left.mp hB) hx hbx
  have hbridge : ∀ x : plane, x ∈ (boundary W)ᶜ → x ∈ closure W.freeSpace →
      x ∈ W.freeSpace := by
    intro x hxU hxcl
    by_contra hxF
    have hxFc : x ∈ (W.freeSpace)ᶜ := hxF
    have h1 : x ∈ frontier W.freeSpace := by
      rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff]
      exact ⟨hxcl, subset_closure hxFc⟩
    exact hxU (frontier_freeSpace_subset W h1)
  have hsub : (boundary W)ᶜ \ W.freeSpace ⊆ (boundary W)ᶜ \ closure W.freeSpace := by
    intro x hx
    have hx' := (Set.mem_sdiff x).mp hx
    apply (Set.mem_sdiff x).mpr
    exact ⟨hx'.1, fun h => hx'.2 (hbridge x hx'.1 h)⟩
  have hcover : S ⊆ W.freeSpace ∪ ((boundary W)ᶜ \ closure W.freeSpace) := by
    intro x hx
    rw [Set.mem_union]
    by_cases hxF : x ∈ W.freeSpace
    · exact Or.inl hxF
    · have hxU : x ∈ (boundary W)ᶜ := hSsubU x hx
      exact Or.inr (hsub ((Set.mem_sdiff x).mpr ⟨hxU, hxF⟩))
  have hopenV : IsOpen ((boundary W)ᶜ \ closure W.freeSpace) :=
    IsOpen.sdiff (isClosed_boundary W).isOpen_compl isClosed_closure
  have hdisj : Disjoint (S ∩ W.freeSpace)
      (S ∩ ((boundary W)ᶜ \ closure W.freeSpace)) := by
    have hbase : Disjoint (closure W.freeSpace) (closure W.freeSpace)ᶜ :=
      Set.disjoint_left.mpr (fun x hx hxd => hxd hx)
    have h1 : S ∩ W.freeSpace ⊆ closure W.freeSpace :=
      Set.Subset.trans Set.inter_subset_right subset_closure
    have h2 : S ∩ ((boundary W)ᶜ \ closure W.freeSpace)
        ⊆ (closure W.freeSpace)ᶜ := by
      intro x hx
      have hxV : x ∈ (boundary W)ᶜ \ closure W.freeSpace :=
        Set.inter_subset_right hx
      exact ((Set.mem_sdiff x).mp hxV).2
    exact Disjoint.mono h1 h2 hbase
  have hempty : ∀ y : plane,
      y ∈ S ∩ (W.freeSpace ∩ ((boundary W)ᶜ \ closure W.freeSpace)) → False := by
    intro y hy
    have hyF : y ∈ S ∩ W.freeSpace := Set.mem_inter (Set.inter_subset_left hy)
      (Set.inter_subset_left (Set.inter_subset_right hy))
    have hyV : y ∈ S ∩ ((boundary W)ᶜ \ closure W.freeSpace) := Set.mem_inter
      (Set.inter_subset_left hy) (Set.inter_subset_right (Set.inter_subset_right hy))
    exact (Set.disjoint_left.mp hdisj) hyF hyV
  by_cases hSF : S ⊆ W.freeSpace
  · exact Or.inl hSF
  · apply Or.inr
    by_contra hcon
    have hne1 : (S ∩ W.freeSpace).Nonempty := by
      by_contra hcon2
      apply hcon
      rw [Set.disjoint_left]
      intro y hyS hyF
      apply hcon2
      exact ⟨y, Set.mem_inter hyS hyF⟩
    have hex : ∃ x ∈ S, x ∉ W.freeSpace := by
      by_contra hcon2
      apply hSF
      intro x hx
      by_contra hxF
      exact hcon2 ⟨x, hx, hxF⟩
    obtain ⟨x, hxS, hxF⟩ := hex
    have hxU : x ∈ (boundary W)ᶜ := hSsubU x hxS
    have hxV : x ∈ (boundary W)ᶜ \ closure W.freeSpace :=
      hsub ((Set.mem_sdiff x).mpr ⟨hxU, hxF⟩)
    have hne2 : (S ∩ ((boundary W)ᶜ \ closure W.freeSpace)).Nonempty :=
      ⟨x, Set.mem_inter hxS hxV⟩
    have hne := hS _ _ W.isOpen_freeSpace hopenV hcover hne1 hne2
    obtain ⟨z, hz⟩ := hne
    exact hempty z hz

/-! ## General-position consequences -/

theorem allVertices_nodup_of_gp {W : Workspace} (hGP : W.GeneralPosition) :
    W.allVertices.Nodup := by
  have hGP' : (xCoordsOf W.allVertices).Pairwise (· ≠ ·) := hGP
  have h : (xCoordsOf W.allVertices).Nodup := List.nodup_iff_pairwise_ne.mpr hGP'
  exact List.Nodup.of_map _ h

theorem eq_of_x_eq_of_gp {W : Workspace} (hGP : W.GeneralPosition) {v w : plane}
    (hv : v ∈ W.allVertices) (hw : w ∈ W.allVertices) (hx : v 0 = w 0) : v = w := by
  have hnod : W.allVertices.Nodup := allVertices_nodup_of_gp hGP
  have hGP' : (xCoordsOf W.allVertices).Pairwise (· ≠ ·) := hGP
  have hmap : (List.map (fun p => p 0) W.allVertices).Nodup :=
    List.nodup_iff_pairwise_ne.mpr hGP'
  exact (List.nodup_map_iff_inj_on hnod).mp hmap v hv w hw hx

/-- Under general position no edge is vertical. -/
theorem edge_x_ne_of_gp {W : Workspace} (hGP : W.GeneralPosition) {e : plane × plane}
    (he : e ∈ edges W) : e.1 0 ≠ e.2 0 := by
  have hmem := mem_allVertices_of_mem_edges he
  have hne : e.1 ≠ e.2 := by
    simp only [edges, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨h3, hnod, hnodeg, hadd⟩ := W.outer.simple
      exact hnodeg e he
    · rw [List.mem_flatten] at he
      obtain ⟨l, hl, he⟩ := he
      rw [List.mem_map] at hl
      obtain ⟨h, hh, rfl⟩ := hl
      obtain ⟨h3, hnod, hnodeg, hadd⟩ := h.simple
      exact hnodeg e he
  intro hcon
  exact hne (eq_of_x_eq_of_gp hGP hmem.1 hmem.2 hcon)

/-! ## Maximal vertical free extensions (index-free specification) -/

/-- `s` is the maximal upward free extension of `v`: it starts at `v`, lies in
`F`, and its top endpoint is not in `F` (the first boundary point above `v`). -/
def IsUpExt (W : Workspace) (v : plane) (s : VSeg) : Prop :=
  s.x = v 0 ∧ s.y₁ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
    (!₂[v 0, s.y₂] : plane) ∉ W.freeSpace

/-- `s` is the maximal downward free extension of `v`. -/
def IsDownExt (W : Workspace) (v : plane) (s : VSeg) : Prop :=
  s.x = v 0 ∧ s.y₂ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
    (!₂[v 0, s.y₁] : plane) ∉ W.freeSpace

/-- The upward direction at `v` is not blocked: points just above `v` are free. -/
def UpFree (W : Workspace) (v : plane) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, v 1 < y → y < v 1 + ε → (!₂[v 0, y] : plane) ∈ W.freeSpace

/-- The downward direction at `v` is not blocked. -/
def DownFree (W : Workspace) (v : plane) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, v 1 - ε < y → y < v 1 → (!₂[v 0, y] : plane) ∈ W.freeSpace

/-- Height of the first boundary hit above `v` (meaningful under `UpFree`). -/
noncomputable def upTop (W : Workspace) (v : plane) : ℝ :=
  sSup {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y → (!₂[v 0, t] : plane) ∈ W.freeSpace}

/-- Height of the first boundary hit below `v` (meaningful under `DownFree`). -/
noncomputable def downBot (W : Workspace) (v : plane) : ℝ :=
  sInf {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 → (!₂[v 0, t] : plane) ∈ W.freeSpace}

/-- The `!₂` point constructor evaluates at `0` to the x-coordinate. -/
theorem pt_apply_zero (a b : ℝ) : ((!₂[a, b] : plane)) 0 = a := rfl

/-- The `!₂` point constructor evaluates at `1` to the y-coordinate. -/
theorem pt_apply_one (a b : ℝ) : ((!₂[a, b] : plane)) 1 = b := rfl

/-- A plane point is determined by its two coordinates. -/
theorem pt_eq_of_coords (p : plane) (a b : ℝ) (hx : p 0 = a) (hy : p 1 = b) :
    p = (!₂[a, b] : plane) := by
  rw [← hx, ← hy]
  ext i
  fin_cases i <;> rfl

/-- Rebuilding a point from its own coordinates is the identity. -/
theorem pt_self (v : plane) : ((!₂[v 0, v 1] : plane)) = v := by
  ext i
  fin_cases i <;> rfl

/-- Distance along a vertical line is the absolute height difference. -/
theorem pt_vert_dist (a t s : ℝ) :
    dist (!₂[a, t] : plane) (!₂[a, s] : plane) = |t - s| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist a a ^ 2 + dist t s ^ 2) = |t - s|
  rw [dist_self, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- A coordinate is bounded by the norm on the plane. -/
theorem coord_abs_le_norm (x : plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at h

/-- Free points have y-coordinate below a uniform bound. -/
theorem free_ycoord_bound (W : Workspace) : ∃ R : ℝ, ∀ p ∈ W.freeSpace, p 1 < R := by
  obtain ⟨R, hR⟩ := (isBounded_freeSpace W).subset_ball (0 : plane)
  exact ⟨R, fun p hp => by
    have hmem := hR hp
    rw [Metric.mem_ball, dist_zero_right] at hmem
    calc p 1 ≤ |p 1| := le_abs_self _
    _ ≤ ‖p‖ := coord_abs_le_norm p 1
    _ < R := hmem⟩

/-- Free points have y-coordinate above a uniform bound. -/
theorem free_ycoord_lower (W : Workspace) : ∃ R : ℝ, ∀ p ∈ W.freeSpace, R < p 1 := by
  obtain ⟨R, hR⟩ := (isBounded_freeSpace W).subset_ball (0 : plane)
  exact ⟨-R, fun p hp => by
    have hmem := hR hp
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have h1 : |p 1| ≤ ‖p‖ := coord_abs_le_norm p 1
    have h2 : -(‖p‖) ≤ p 1 := neg_le_of_abs_le h1
    linarith⟩

/-- The upward free-height set is bounded above. -/
theorem upSet_bddAbove (W : Workspace) (v : plane) :
    BddAbove {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
      (!₂[v 0, t] : plane) ∈ W.freeSpace} := by
  obtain ⟨R, hR⟩ := free_ycoord_bound W
  refine ⟨2 * R - v 1, fun y hy => ?_⟩
  obtain ⟨hvy, hfree⟩ := hy
  have hm1 : v 1 < (v 1 + y) / 2 := by linarith
  have hm2 : (v 1 + y) / 2 < y := by linarith
  have hpt := hfree _ hm1 hm2
  have hlt := hR _ hpt
  rw [pt_apply_one] at hlt
  linarith

/-- The downward free-height set is bounded below. -/
theorem downSet_bddBelow (W : Workspace) (v : plane) :
    BddBelow {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace} := by
  obtain ⟨R, hR⟩ := free_ycoord_lower W
  refine ⟨2 * R - v 1, fun y hy => ?_⟩
  obtain ⟨hvy, hfree⟩ := hy
  have hm1 : y < (y + v 1) / 2 := by linarith
  have hm2 : (y + v 1) / 2 < v 1 := by linarith
  have hpt := hfree _ hm1 hm2
  have hlt := hR _ hpt
  rw [pt_apply_one] at hlt
  linarith

/-- The upward free-height set is nonempty under `UpFree`. -/
theorem upSet_nonempty {W : Workspace} {v : plane} (h : UpFree W v) :
    {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
      (!₂[v 0, t] : plane) ∈ W.freeSpace}.Nonempty := by
  obtain ⟨ε, hε, hfree⟩ := h
  exact ⟨v 1 + ε / 2, by linarith, fun t ht1 ht2 => hfree t ht1 (by linarith)⟩

/-- The downward free-height set is nonempty under `DownFree`. -/
theorem downSet_nonempty {W : Workspace} {v : plane} (h : DownFree W v) :
    {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace}.Nonempty := by
  obtain ⟨ε, hε, hfree⟩ := h
  exact ⟨v 1 - ε / 2, by linarith, fun t ht1 ht2 => hfree t (by linarith) ht2⟩

theorem lt_upTop {W : Workspace} {v : plane} (h : UpFree W v) : v 1 < upTop W v := by
  obtain ⟨ε, hε, hfree⟩ := h
  have hmem : v 1 + ε / 2 ∈ {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
      (!₂[v 0, t] : plane) ∈ W.freeSpace} :=
    ⟨by linarith, fun t ht1 ht2 => hfree t ht1 (by linarith)⟩
  have hle : v 1 + ε / 2 ≤ upTop W v := le_csSup (upSet_bddAbove W v) hmem
  linarith

theorem downBot_lt {W : Workspace} {v : plane} (h : DownFree W v) : downBot W v < v 1 := by
  obtain ⟨ε, hε, hfree⟩ := h
  have hmem : v 1 - ε / 2 ∈ {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace} :=
    ⟨by linarith, fun t ht1 ht2 => hfree t (by linarith) ht2⟩
  have hle : downBot W v ≤ v 1 - ε / 2 := csInf_le (downSet_bddBelow W v) hmem
  linarith

/-- The upward wall of `v`. -/
noncomputable def upExt (W : Workspace) (v : plane) (h : UpFree W v) : VSeg :=
  ⟨v 0, v 1, upTop W v, lt_upTop h⟩

/-- The downward wall of `v`. -/
noncomputable def downExt (W : Workspace) (v : plane) (h : DownFree W v) : VSeg :=
  ⟨v 0, downBot W v, v 1, downBot_lt h⟩

theorem isUpExt_upExt {W : Workspace} {v : plane} (h : UpFree W v) :
    IsUpExt W v (upExt W v h) := by
  have hx0 : (upExt W v h).x = v 0 := rfl
  have hy1 : (upExt W v h).y₁ = v 1 := rfl
  have hy2 : (upExt W v h).y₂ = upTop W v := rfl
  refine ⟨hx0, hy1, ?_, ?_⟩
  · intro p hp
    simp only [VSeg.carrier, Set.mem_ofPred_eq, hx0, hy1, hy2] at hp
    obtain ⟨hpx, hpy1, hpy2⟩ := hp
    obtain ⟨y, hy_mem, hpy⟩ :=
      (lt_csSup_iff (upSet_bddAbove W v) (upSet_nonempty h)).mp hpy2
    have hpt := hy_mem.2 _ hpy1 hpy
    have hpeq : p = (!₂[v 0, p 1] : plane) := pt_eq_of_coords p _ _ hpx rfl
    rw [hpeq]
    exact hpt
  · rw [hy2]
    intro htop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp W.isOpen_freeSpace _ htop
    have hmem : upTop W v + δ / 2 ∈ {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
        (!₂[v 0, t] : plane) ∈ W.freeSpace} := by
      refine ⟨lt_of_lt_of_le (lt_upTop h) (by linarith), fun t ht1 ht2 => ?_⟩
      by_cases hle : t ≤ upTop W v
      · by_cases heq : t = upTop W v
        · subst heq
          exact htop
        · have hlt : t < sSup {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y →
            (!₂[v 0, t] : plane) ∈ W.freeSpace} := lt_of_le_of_ne hle heq
          obtain ⟨y, hy_mem, hty⟩ :=
            (lt_csSup_iff (upSet_bddAbove W v) (upSet_nonempty h)).mp hlt
          exact hy_mem.2 _ ht1 hty
      · replace hle := lt_of_not_ge hle
        have hdist : dist (!₂[v 0, t] : plane) (!₂[v 0, upTop W v] : plane) < δ := by
          rw [pt_vert_dist, abs_of_pos (sub_pos.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle2 : upTop W v + δ / 2 ≤ upTop W v :=
      le_csSup (upSet_bddAbove W v) hmem
    linarith [hδ]

theorem isDownExt_downExt {W : Workspace} {v : plane} (h : DownFree W v) :
    IsDownExt W v (downExt W v h) := by
  have hx0 : (downExt W v h).x = v 0 := rfl
  have hy1 : (downExt W v h).y₁ = downBot W v := rfl
  have hy2 : (downExt W v h).y₂ = v 1 := rfl
  refine ⟨hx0, hy2, ?_, ?_⟩
  · intro p hp
    simp only [VSeg.carrier, Set.mem_ofPred_eq, hx0, hy1, hy2] at hp
    obtain ⟨hpx, hpy1, hpy2⟩ := hp
    obtain ⟨y, hy_mem, hpy⟩ :=
      (csInf_lt_iff (downSet_bddBelow W v) (downSet_nonempty h)).mp hpy1
    have hpt := hy_mem.2 _ hpy hpy2
    have hpeq : p = (!₂[v 0, p 1] : plane) := pt_eq_of_coords p _ _ hpx rfl
    rw [hpeq]
    exact hpt
  · rw [hy1]
    intro hbot
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp W.isOpen_freeSpace _ hbot
    have hmem : downBot W v - δ / 2 ∈ {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
        (!₂[v 0, t] : plane) ∈ W.freeSpace} := by
      refine ⟨lt_of_le_of_lt (by linarith) (downBot_lt h), fun t ht1 ht2 => ?_⟩
      by_cases hle : downBot W v ≤ t
      · by_cases heq : t = downBot W v
        · subst heq
          exact hbot
        · have hlt : sInf {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 →
            (!₂[v 0, t] : plane) ∈ W.freeSpace} < t :=
            lt_of_le_of_ne hle (Ne.symm heq)
          obtain ⟨y, hy_mem, hty⟩ :=
            (csInf_lt_iff (downSet_bddBelow W v) (downSet_nonempty h)).mp hlt
          exact hy_mem.2 _ hty ht2
      · replace hle := lt_of_not_ge hle
        have hdist : dist (!₂[v 0, t] : plane) (!₂[v 0, downBot W v] : plane) < δ := by
          rw [pt_vert_dist, abs_of_neg (sub_neg.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle2 : downBot W v ≤ downBot W v - δ / 2 :=
      csInf_le (downSet_bddBelow W v) hmem
    linarith [hδ]

theorem upFree_iff {W : Workspace} {v : plane} : UpFree W v ↔ ∃ s, IsUpExt W v s := by
  constructor
  · intro h
    exact ⟨upExt W v h, isUpExt_upExt h⟩
  · rintro ⟨s, hsx, hsy1, hssub, hstop⟩
    refine ⟨s.y₂ - s.y₁, by have h3 := s.y₁_lt_y₂; linarith, fun y hy1' hy2' => ?_⟩
    have hmem : (!₂[v 0, y] : plane) ∈ s.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
      exact ⟨hsx.symm, by rw [hsy1]; exact hy1', by linarith⟩
    exact hssub hmem

theorem downFree_iff {W : Workspace} {v : plane} : DownFree W v ↔ ∃ s, IsDownExt W v s := by
  constructor
  · intro h
    exact ⟨downExt W v h, isDownExt_downExt h⟩
  · rintro ⟨s, hsx, hsy2, hssub, hsbot⟩
    refine ⟨s.y₂ - s.y₁, by have h3 := s.y₁_lt_y₂; linarith, fun y hy1' hy2' => ?_⟩
    have hmem : (!₂[v 0, y] : plane) ∈ s.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
      exact ⟨hsx.symm, by linarith, by rw [hsy2]; exact hy2'⟩
    exact hssub hmem

theorem IsUpExt.unique {W : Workspace} {v : plane} {s t : VSeg}
    (hs : IsUpExt W v s) (ht : IsUpExt W v t) : s = t := by
  obtain ⟨hsx, hsy1, hssub, hstop⟩ := hs
  obtain ⟨htx, hty1, htsub, httop⟩ := ht
  have h2 : s.y₂ = t.y₂ := by
    apply le_antisymm
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[v 0, t.y₂] : plane) ∈ s.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
        refine ⟨?_, ?_, ?_⟩
        · exact hsx.symm
        · rw [hsy1]
          have h3 := t.y₁_lt_y₂
          rw [hty1] at h3
          exact h3
        · exact hlt
      exact httop (hssub hmem)
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[v 0, s.y₂] : plane) ∈ t.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
        refine ⟨?_, ?_, ?_⟩
        · exact htx.symm
        · rw [hty1]
          have h3 := s.y₁_lt_y₂
          rw [hsy1] at h3
          exact h3
        · exact hlt
      exact hstop (htsub hmem)
  cases s
  cases t
  simp_all

theorem IsDownExt.unique {W : Workspace} {v : plane} {s t : VSeg}
    (hs : IsDownExt W v s) (ht : IsDownExt W v t) : s = t := by
  obtain ⟨hsx, hsy2, hssub, hsbot⟩ := hs
  obtain ⟨htx, hty2, htsub, htbot⟩ := ht
  have h1 : s.y₁ = t.y₁ := by
    apply le_antisymm
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[v 0, s.y₁] : plane) ∈ t.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
        refine ⟨?_, ?_, ?_⟩
        · exact htx.symm
        · exact hlt
        · rw [hty2]
          have h3 := s.y₁_lt_y₂
          rw [hsy2] at h3
          exact h3
      exact hsbot (htsub hmem)
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[v 0, t.y₁] : plane) ∈ s.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
        refine ⟨?_, ?_, ?_⟩
        · exact hsx.symm
        · exact hlt
        · rw [hsy2]
          have h3 := t.y₁_lt_y₂
          rw [hty2] at h3
          exact h3
      exact htbot (hssub hmem)
  cases s
  cases t
  simp_all

/-- Maximality reading of the specification (uses `isOpen_freeSpace`). -/
theorem isUpExt_iff_maximal {W : Workspace} {v : plane} {s : VSeg} :
    IsUpExt W v s ↔ s.x = v 0 ∧ s.y₁ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
      ∀ s' : VSeg, s'.x = v 0 → s'.y₁ = v 1 → s'.carrier ⊆ W.freeSpace → s'.y₂ ≤ s.y₂ := by
  constructor
  · rintro ⟨hsx, hsy1, hssub, hstop⟩
    refine ⟨hsx, hsy1, hssub, fun s' hx' hy1' hsub' => ?_⟩
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hmem : (!₂[v 0, s.y₂] : plane) ∈ s'.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
      refine ⟨?_, ?_, ?_⟩
      · exact hx'.symm
      · rw [hy1']
        have h3 := s.y₁_lt_y₂
        rw [hsy1] at h3
        exact h3
      · exact hlt
    exact hstop (hsub' hmem)
  · rintro ⟨hsx, hsy1, hssub, hmax⟩
    refine ⟨hsx, hsy1, hssub, ?_⟩
    intro htop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp W.isOpen_freeSpace _ htop
    have hlt : v 1 < s.y₂ + δ / 2 := by
      have h3 := s.y₁_lt_y₂
      rw [hsy1] at h3
      linarith
    set s' : VSeg := ⟨v 0, v 1, s.y₂ + δ / 2, hlt⟩ with hs'def
    have hsub' : s'.carrier ⊆ W.freeSpace := by
      intro p hp
      simp only [VSeg.carrier, Set.mem_ofPred_eq] at hp
      obtain ⟨hpx, hpy1, hpy2⟩ := hp
      have hpx' : p 0 = v 0 := hpx
      have hpy1' : v 1 < p 1 := hpy1
      have hpy2' : p 1 < s.y₂ + δ / 2 := hpy2
      by_cases hle : p 1 < s.y₂
      · have hmem : p ∈ s.carrier := by
          simp only [VSeg.carrier, Set.mem_ofPred_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [hpx']
            exact hsx.symm
          · rw [hsy1]
            exact hpy1'
          · exact hle
        exact hssub hmem
      · replace hle := not_lt.mp hle
        have hpeq : p = (!₂[v 0, p 1] : plane) := pt_eq_of_coords p _ _ hpx' rfl
        have hdist : dist p (!₂[v 0, s.y₂] : plane) < δ := by
          rw [hpeq, pt_vert_dist, abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle := hmax s' rfl rfl hsub'
    have hcon : s.y₂ + δ / 2 ≤ s.y₂ := hle
    linarith [hδ]

theorem isDownExt_iff_maximal {W : Workspace} {v : plane} {s : VSeg} :
    IsDownExt W v s ↔ s.x = v 0 ∧ s.y₂ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
      ∀ s' : VSeg, s'.x = v 0 → s'.y₂ = v 1 → s'.carrier ⊆ W.freeSpace → s.y₁ ≤ s'.y₁ := by
  constructor
  · rintro ⟨hsx, hsy2, hssub, hsbot⟩
    refine ⟨hsx, hsy2, hssub, fun s' hx' hy2' hsub' => ?_⟩
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hmem : (!₂[v 0, s.y₁] : plane) ∈ s'.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
      refine ⟨?_, ?_, ?_⟩
      · exact hx'.symm
      · exact hlt
      · rw [hy2']
        have h3 := s.y₁_lt_y₂
        rw [hsy2] at h3
        exact h3
    exact hsbot (hsub' hmem)
  · rintro ⟨hsx, hsy2, hssub, hmax⟩
    refine ⟨hsx, hsy2, hssub, ?_⟩
    intro hbot
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp W.isOpen_freeSpace _ hbot
    have hlt : s.y₁ - δ / 2 < v 1 := by
      have h3 := s.y₁_lt_y₂
      rw [hsy2] at h3
      linarith
    set s' : VSeg := ⟨v 0, s.y₁ - δ / 2, v 1, hlt⟩ with hs'def
    have hsub' : s'.carrier ⊆ W.freeSpace := by
      intro p hp
      simp only [VSeg.carrier, Set.mem_ofPred_eq] at hp
      obtain ⟨hpx, hpy1, hpy2⟩ := hp
      have hpx' : p 0 = v 0 := hpx
      have hpy1' : s.y₁ - δ / 2 < p 1 := hpy1
      have hpy2' : p 1 < v 1 := hpy2
      by_cases hle : s.y₁ < p 1
      · have hmem : p ∈ s.carrier := by
          simp only [VSeg.carrier, Set.mem_ofPred_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [hpx']
            exact hsx.symm
          · exact hle
          · rw [hsy2]
            exact hpy2'
        exact hssub hmem
      · replace hle := not_lt.mp hle
        have hpeq : p = (!₂[v 0, p 1] : plane) := pt_eq_of_coords p _ _ hpx' rfl
        have hdist : dist p (!₂[v 0, s.y₁] : plane) < δ := by
          rw [hpeq, pt_vert_dist, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle := hmax s' rfl rfl hsub'
    have hcon : s.y₁ ≤ s.y₁ - δ / 2 := hle
    linarith [hδ]

/-- The upward extension stops at the first boundary point. -/
theorem IsUpExt.top_mem_boundary {W : Workspace} {v : plane} {s : VSeg}
    (h : IsUpExt W v s) : (!₂[v 0, s.y₂] : plane) ∈ boundary W := by
  obtain ⟨hsx, hsy1, hssub, hstop⟩ := h
  apply frontier_freeSpace_subset
  rw [← closure_sdiff_interior, Set.mem_sdiff]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set d : ℝ := min (ε / 2) ((s.y₂ - s.y₁) / 2) with hddef
    have h3 := s.y₁_lt_y₂
    have hdpos : 0 < d := by
      rw [hddef]
      exact lt_min (by linarith) (by linarith)
    refine ⟨(!₂[v 0, s.y₂ - d] : plane), ?_, ?_⟩
    · apply hssub
      rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
      refine ⟨?_, ?_, ?_⟩
      · exact hsx.symm
      · rw [hsy1]
        have hdle : d ≤ (s.y₂ - s.y₁) / 2 := by
          rw [hddef]
          exact min_le_right _ _
        linarith
      · linarith [hdpos]
    · rw [pt_vert_dist]
      have hdε : d < ε := by
        have hle : d ≤ ε / 2 := by
          rw [hddef]
          exact min_le_left _ _
        linarith
      have hdeq : |s.y₂ - (s.y₂ - d)| = d := by
        have hring : s.y₂ - (s.y₂ - d) = d := by ring
        rw [hring, abs_of_pos hdpos]
      rw [hdeq]
      exact hdε
  · rw [W.isOpen_freeSpace.interior_eq]
    exact hstop

theorem IsDownExt.bot_mem_boundary {W : Workspace} {v : plane} {s : VSeg}
    (h : IsDownExt W v s) : (!₂[v 0, s.y₁] : plane) ∈ boundary W := by
  obtain ⟨hsx, hsy2, hssub, hsbot⟩ := h
  apply frontier_freeSpace_subset
  rw [← closure_sdiff_interior, Set.mem_sdiff]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set d : ℝ := min (ε / 2) ((s.y₂ - s.y₁) / 2) with hddef
    have h3 := s.y₁_lt_y₂
    have hdpos : 0 < d := by
      rw [hddef]
      exact lt_min (by linarith) (by linarith)
    refine ⟨(!₂[v 0, s.y₁ + d] : plane), ?_, ?_⟩
    · apply hssub
      rw [VSeg.carrier, Set.mem_ofPred_eq, pt_apply_zero, pt_apply_one]
      refine ⟨?_, ?_, ?_⟩
      · exact hsx.symm
      · linarith [hdpos]
      · rw [hsy2]
        have hdle : d ≤ (s.y₂ - s.y₁) / 2 := by
          rw [hddef]
          exact min_le_right _ _
        linarith
    · rw [pt_vert_dist]
      have hdε : d < ε := by
        have hle : d ≤ ε / 2 := by
          rw [hddef]
          exact min_le_left _ _
        linarith
      have hdeq : |s.y₁ - (s.y₁ + d)| = d := by
        have hring : s.y₁ - (s.y₁ + d) = -d := by ring
        rw [hring, abs_neg, abs_of_pos hdpos]
      rw [hdeq]
      exact hdε
  · rw [W.isOpen_freeSpace.interior_eq]
    exact hsbot

/-- Under GP the terminal hit of a vertex wall lies in an edge's relative interior. -/
theorem IsUpExt.top_mem_openSegment {W : Workspace} (hGP : W.GeneralPosition)
    {v : plane} (hv : v ∈ W.allVertices) {s : VSeg} (h : IsUpExt W v s) :
    ∃ e ∈ edges W, (!₂[v 0, s.y₂] : plane) ∈ openSegment ℝ e.1 e.2 := by
  have hmem := h.top_mem_boundary
  obtain ⟨hsx, hsy1, hssub, hstop⟩ := h
  rw [boundary, Set.mem_ofPred_eq] at hmem
  obtain ⟨e, he, hseg⟩ := hmem
  rw [segment, Set.mem_ofPred_eq] at hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by
      rw [ha0, zero_add] at hab
      exact hab
    rw [ha0, zero_smul, zero_add, hb1, one_smul] at heq
    have he2mem : e.2 ∈ W.allVertices := (mem_allVertices_of_mem_edges he).2
    have hx : e.2 0 = v 0 := by
      rw [heq, pt_apply_zero]
    have heqv : e.2 = v := eq_of_x_eq_of_gp hGP he2mem hv hx
    have hcongr : e.2 1 = v 1 := congrArg (fun p : plane => p 1) heqv
    rw [heq, pt_apply_one] at hcongr
    have h3 := s.y₁_lt_y₂
    have hfalse : False := by linarith
    exact False.elim hfalse
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by
        rw [hb0, add_zero] at hab
        exact hab
      rw [hb0, zero_smul, add_zero, ha1, one_smul] at heq
      have he1mem : e.1 ∈ W.allVertices := (mem_allVertices_of_mem_edges he).1
      have hx : e.1 0 = v 0 := by
        rw [heq, pt_apply_zero]
      have heqv : e.1 = v := eq_of_x_eq_of_gp hGP he1mem hv hx
      have hcongr : e.1 1 = v 1 := congrArg (fun p : plane => p 1) heqv
      rw [heq, pt_apply_one] at hcongr
      have h3 := s.y₁_lt_y₂
      have hfalse : False := by linarith
      exact False.elim hfalse
    · refine ⟨e, he, ?_⟩
      rw [openSegment, Set.mem_ofPred_eq]
      exact ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0),
        hab, heq⟩

theorem IsDownExt.bot_mem_openSegment {W : Workspace} (hGP : W.GeneralPosition)
    {v : plane} (hv : v ∈ W.allVertices) {s : VSeg} (h : IsDownExt W v s) :
    ∃ e ∈ edges W, (!₂[v 0, s.y₁] : plane) ∈ openSegment ℝ e.1 e.2 := by
  have hmem := h.bot_mem_boundary
  obtain ⟨hsx, hsy2, hssub, hsbot⟩ := h
  rw [boundary, Set.mem_ofPred_eq] at hmem
  obtain ⟨e, he, hseg⟩ := hmem
  rw [segment, Set.mem_ofPred_eq] at hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by
      rw [ha0, zero_add] at hab
      exact hab
    rw [ha0, zero_smul, zero_add, hb1, one_smul] at heq
    have he2mem : e.2 ∈ W.allVertices := (mem_allVertices_of_mem_edges he).2
    have hx : e.2 0 = v 0 := by
      rw [heq, pt_apply_zero]
    have heqv : e.2 = v := eq_of_x_eq_of_gp hGP he2mem hv hx
    have hcongr : e.2 1 = v 1 := congrArg (fun p : plane => p 1) heqv
    rw [heq, pt_apply_one] at hcongr
    have h3 := s.y₁_lt_y₂
    have hfalse : False := by linarith
    exact False.elim hfalse
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by
        rw [hb0, add_zero] at hab
        exact hab
      rw [hb0, zero_smul, add_zero, ha1, one_smul] at heq
      have he1mem : e.1 ∈ W.allVertices := (mem_allVertices_of_mem_edges he).1
      have hx : e.1 0 = v 0 := by
        rw [heq, pt_apply_zero]
      have heqv : e.1 = v := eq_of_x_eq_of_gp hGP he1mem hv hx
      have hcongr : e.1 1 = v 1 := congrArg (fun p : plane => p 1) heqv
      rw [heq, pt_apply_one] at hcongr
      have h3 := s.y₁_lt_y₂
      have hfalse : False := by linarith
      exact False.elim hfalse
    · refine ⟨e, he, ?_⟩
      rw [openSegment, Set.mem_ofPred_eq]
      exact ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0),
        hab, heq⟩

/-! ## The wall set and its list -/

/-- Index-free wall specification: maximal up/down extensions of input vertices. -/
def wallSet (W : Workspace) : Set VSeg :=
  {s | ∃ v ∈ W.allVertices, IsUpExt W v s ∨ IsDownExt W v s}

open scoped Classical in
/-- The (at most two) walls of one vertex; blocked directions give none. -/
noncomputable def vertexWalls (W : Workspace) (v : plane) : List VSeg :=
  (if h : UpFree W v then [upExt W v h] else []) ++
    (if h : DownFree W v then [downExt W v h] else [])

/-- All walls, vertex by vertex (outer vertices first). -/
noncomputable def wallList (W : Workspace) : List VSeg :=
  W.allVertices.flatMap (vertexWalls W)

/-- Membership in one vertex's walls, without `dite`. -/
theorem mem_vertexWalls {W : Workspace} {v : plane} {s : VSeg} :
    s ∈ vertexWalls W v ↔ (∃ h : UpFree W v, s = upExt W v h) ∨
      (∃ h : DownFree W v, s = downExt W v h) := by
  classical
  simp only [vertexWalls]
  by_cases hu : UpFree W v <;> by_cases hd : DownFree W v
  · rw [dite_eq_left hu, dite_eq_left hd]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨hu, rfl⟩
      · exact Or.inr ⟨hd, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rw [dite_eq_left hu, dite_eq_right hd]
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · rintro rfl
      exact Or.inl ⟨hu, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨hd', _⟩)
      · exact rfl
      · exact absurd hd' hd
  · rw [dite_eq_right hu, dite_eq_left hd]
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or]
    constructor
    · rintro rfl
      exact Or.inr ⟨hd, rfl⟩
    · rintro (⟨hu', _⟩ | ⟨_, rfl⟩)
      · exact absurd hu' hu
      · exact rfl
  · rw [dite_eq_right hu, dite_eq_right hd]
    simp only [List.mem_append, List.not_mem_nil, or_false]
    constructor
    · intro hcon
      exact False.elim hcon
    · rintro (⟨hu', _⟩ | ⟨hd', _⟩)
      · exact absurd hu' hu
      · exact absurd hd' hd

/-- Walls of `v` sit above `v`'s x-coordinate. -/
theorem vertexWalls_mem_x {W : Workspace} {v : plane} {s : VSeg}
    (hmem : s ∈ vertexWalls W v) : s.x = v 0 := by
  rw [mem_vertexWalls] at hmem
  rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rfl

theorem mem_wallList_iff {W : Workspace} {s : VSeg} : s ∈ wallList W ↔ s ∈ wallSet W := by
  simp only [wallList, List.mem_flatMap, wallSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hmem⟩
    rw [mem_vertexWalls] at hmem
    rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨v, hv, Or.inl (isUpExt_upExt h)⟩
    · exact ⟨v, hv, Or.inr (isDownExt_downExt h)⟩
  · rintro ⟨v, hv, h | h⟩
    · have hu : UpFree W v := upFree_iff.mpr ⟨s, h⟩
      exact ⟨v, hv, mem_vertexWalls.mpr (Or.inl ⟨hu, IsUpExt.unique h (isUpExt_upExt hu)⟩)⟩
    · have hd : DownFree W v := downFree_iff.mpr ⟨s, h⟩
      exact ⟨v, hv, mem_vertexWalls.mpr (Or.inr ⟨hd, IsDownExt.unique h (isDownExt_downExt hd)⟩)⟩

theorem length_vertexWalls_le (W : Workspace) (v : plane) : (vertexWalls W v).length ≤ 2 := by
  classical
  simp only [vertexWalls]
  by_cases hu : UpFree W v <;> by_cases hd : DownFree W v
  · rw [dite_eq_left hu, dite_eq_left hd, List.length_append, List.length_singleton,
      List.length_singleton]
  · rw [dite_eq_left hu, dite_eq_right hd, List.append_nil, List.length_singleton]
    decide
  · rw [dite_eq_right hu, dite_eq_left hd, List.nil_append, List.length_singleton]
    decide
  · rw [dite_eq_right hu, dite_eq_right hd, List.append_nil]
    decide

theorem length_wallList_le (W : Workspace) : (wallList W).length ≤ 2 * W.vertexCount := by
  have h : ∀ l : List plane,
      ((l.map fun a => (vertexWalls W a).length).sum ≤ 2 * l.length) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h2 := length_vertexWalls_le W a
      omega
  rw [wallList, List.length_flatMap, ← length_allVertices]
  exact h _

theorem wallList_nodup {W : Workspace} (hGP : W.GeneralPosition) : (wallList W).Nodup := by
  rw [wallList, List.nodup_flatMap]
  constructor
  · intro x hx
    classical
    simp only [vertexWalls]
    by_cases hu : UpFree W x <;> by_cases hd : DownFree W x
    · rw [dite_eq_left hu, dite_eq_left hd, List.singleton_append, List.nodup_cons]
      constructor
      · rw [List.mem_singleton]
        intro heq
        have h1 : (upExt W x hu).y₁ = (downExt W x hd).y₁ := congrArg VSeg.y₁ heq
        have h2 : x 1 = downBot W x := h1
        have h3 := downBot_lt hd
        linarith
      · exact List.nodup_singleton _
    · rw [dite_eq_left hu, dite_eq_right hd, List.append_nil]
      exact List.nodup_singleton _
    · rw [dite_eq_right hu, dite_eq_left hd, List.nil_append]
      exact List.nodup_singleton _
    · rw [dite_eq_right hu, dite_eq_right hd, List.append_nil]
      exact List.nodup_nil
  · have hnodup := allVertices_nodup_of_gp hGP
    have gen : ∀ l : List plane, l.Nodup → (∀ a ∈ l, a ∈ W.allVertices) →
        List.Pairwise (Function.onFun List.Disjoint (vertexWalls W)) l := by
      intro l
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons a t ih =>
        intro hnod hall
        rw [List.nodup_cons] at hnod
        rw [List.pairwise_cons]
        constructor
        · intro b hb
          have haV : a ∈ W.allVertices := hall a (List.mem_cons.mpr (Or.inl rfl))
          have hbV : b ∈ W.allVertices := hall b (List.mem_cons.mpr (Or.inr hb))
          have hne : a ≠ b := by
            intro heq
            subst heq
            exact hnod.1 hb
          have hx : a 0 ≠ b 0 := fun heq => hne (eq_of_x_eq_of_gp hGP haV hbV heq)
          intro s hsa hsb
          have h1 := vertexWalls_mem_x hsa
          have h2 := vertexWalls_mem_x hsb
          exact hx (h1.symm.trans h2)
        · exact ih hnod.2 (fun c hc => hall c (List.mem_cons.mpr (Or.inr hc)))
    exact gen _ hnodup (fun a ha => ha)

theorem wallSet_disjoint {W : Workspace} (hGP : W.GeneralPosition) {s t : VSeg}
    (hs : s ∈ wallSet W) (ht : t ∈ wallSet W) (hne : s ≠ t) :
    Disjoint s.carrier t.carrier := by
  simp only [wallSet, Set.mem_ofPred_eq] at hs ht
  obtain ⟨v, hv, hvs⟩ := hs
  obtain ⟨w, hw, hwt⟩ := ht
  by_cases heq : v = w
  · subst heq
    rcases hvs with hvs | hvs <;> rcases hwt with hwt | hwt
    · exact absurd (IsUpExt.unique hvs hwt) hne
    · rw [Set.disjoint_left]
      intro p hps hpt
      simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps hpt
      have g1 : v 1 < p 1 := by
        rw [← hvs.2.1]
        exact hps.2.1
      have g2 : p 1 < v 1 := by
        rw [← hwt.2.1]
        exact hpt.2.2
      linarith
    · rw [Set.disjoint_left]
      intro p hps hpt
      simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps hpt
      have g1 : p 1 < v 1 := by
        rw [← hvs.2.1]
        exact hps.2.2
      have g2 : v 1 < p 1 := by
        rw [← hwt.2.1]
        exact hpt.2.1
      linarith
    · exact absurd (IsDownExt.unique hvs hwt) hne
  · have hx : v 0 ≠ w 0 := fun heq' => heq (eq_of_x_eq_of_gp hGP hv hw heq')
    have hsx : s.x = v 0 := by
      rcases hvs with h | h <;> exact h.1
    have htx : t.x = w 0 := by
      rcases hwt with h | h <;> exact h.1
    rw [Set.disjoint_left]
    intro p hps hpt
    simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps hpt
    have e1 : p 0 = v 0 := hps.1.trans hsx
    have e2 : p 0 = w 0 := hpt.1.trans htx
    exact hx (e1.symm.trans e2)

/-- Wall carriers lie in free space; both open endpoints lie outside it. -/
theorem wallSet_carrier_subset {W : Workspace} {s : VSeg} (hs : s ∈ wallSet W) :
    s.carrier ⊆ W.freeSpace := by
  simp only [wallSet, Set.mem_ofPred_eq] at hs
  obtain ⟨v, hv, h | h⟩ := hs
  · exact h.2.2.1
  · exact h.2.2.1

theorem wallSet_endpoints_not_mem {W : Workspace} {s : VSeg} (hs : s ∈ wallSet W) :
    (!₂[s.x, s.y₁] : plane) ∉ W.freeSpace ∧ (!₂[s.x, s.y₂] : plane) ∉ W.freeSpace := by
  simp only [wallSet, Set.mem_ofPred_eq] at hs
  obtain ⟨v, hv, h | h⟩ := hs
  · obtain ⟨hsx, hsy1, hssub, hstop⟩ := h
    have hvF : v ∉ W.freeSpace := by
      have hmem := mem_boundary_of_mem_allVertices hv
      exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hmem
    constructor
    · rw [hsx, hsy1, pt_self]
      exact hvF
    · rw [hsx]
      exact hstop
  · obtain ⟨hsx, hsy2, hssub, hsbot⟩ := h
    have hvF : v ∉ W.freeSpace := by
      have hmem := mem_boundary_of_mem_allVertices hv
      exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hmem
    constructor
    · rw [hsx]
      exact hsbot
    · rw [hsx, hsy2, pt_self]
      exact hvF

end Cslib.Planning.MotionPlanning.VerticalDecomposition
