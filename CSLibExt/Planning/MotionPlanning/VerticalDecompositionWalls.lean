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
# Vertical decomposition: boundary and vertex walls

For a bounded polygonal workspace `W` (PolygonalWorkspace) in general position
(pairwise distinct vertex x-coordinates), the walls of LaValle's vertical
decomposition (Planning Algorithms, Sec. 6.2.2) are the nonempty maximal upward
and downward free extensions of the input vertices, stopping at the first
outer/hole boundary point. This module defines them index-free (`IsUpExt`,
`IsDownExt`), constructs them (`upExt`, `downExt` via `sSup`/`sInf`), and lists
them (`wallList`). The counting content proved here is the per-cycle edge
counts `length_cyclicEdgesAux`, `length_cyclicEdges` and
`map_length_cyclicEdges`, the edge and vertex counts `length_edges` and
`length_allVertices` (both n), the wall bounds `length_vertexWalls_le` (at
most two per vertex) and `length_wallList_le` (at most 2n) and, in general
position, the incidence bound `length_filter_incident_edges_le` (at most
two edges per vertex); the module also proves
existence and uniqueness of the extensions, endpoint and boundary facts,
disjointness of distinct walls, and, in general position, that the wall list
has no duplicates.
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

/-- The number of directed edges equals the vertex count. -/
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

/-- An equality filter of a duplicate-free list has length at most one. -/
private theorem length_filter_eq_le_one_of_nodup {α : Type*}
    [DecidableEq α] {l : List α} (h : l.Nodup) (v : α) :
    (l.filter (fun u => u = v)).length ≤ 1 := by
  simpa only [List.filter_eq, List.length_replicate] using
    (List.nodup_iff_count_le_one.mp h v)

/-- An `∨`-filter length is bounded by the sum of the two filter lengths. -/
private theorem length_filter_or_le {α : Type*} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (l : List α) :
    (l.filter (fun a => p a ∨ q a)).length ≤
      (l.filter p).length + (l.filter q).length := by
  have h := congrArg Multiset.card
    (Multiset.filter_add_filter p q (l : Multiset α))
  simp only [Multiset.card_add, Multiset.filter_coe, Multiset.coe_card] at h
  omega

/-- For nonempty `vs`, second components of `cyclicEdgesAux` are the tail followed by `first`. -/
theorem map_snd_cyclicEdgesAux (first : plane) :
    ∀ vs : List plane, vs ≠ [] →
      (cyclicEdgesAux first vs).map Prod.snd = vs.tail ++ [first] := by
  intro vs
  induction vs with
  | nil => intro h; exact absurd rfl h
  | cons v vs ih =>
    cases vs with
    | nil => simp [cyclicEdgesAux]
    | cons w ws => simp [cyclicEdgesAux, ih]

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

/-- First-endpoint filter length over `cyclicEdges` matches the vertices. -/
private theorem length_filter_fst_cyclicEdges (vs : List plane)
    (v : plane) :
    ((cyclicEdges vs).filter (fun e => e.1 = v)).length =
      (vs.filter (fun u => u = v)).length := by
  simp only [← List.countP_eq_length_filter]
  conv_rhs => rw [← map_fst_cyclicEdges vs]
  exact (List.countP_map (p := fun u => decide (u = v)) (f := Prod.fst)).symm

/-- Second-endpoint filter length over `cyclicEdges` matches the vertices. -/
private theorem length_filter_snd_cyclicEdges (vs : List plane)
    (v : plane) :
    ((cyclicEdges vs).filter (fun e => e.2 = v)).length =
      (vs.filter (fun u => u = v)).length := by
  cases vs with
  | nil => simp [cyclicEdges]
  | cons v₀ vs' =>
    simp only [← List.countP_eq_length_filter]
    have hMap : ((cyclicEdges (v₀ :: vs')).map Prod.snd) = vs' ++ [v₀] :=
      map_snd_cyclicEdgesAux v₀ (v₀ :: vs') (List.cons_ne_nil _ _)
    have hCount : List.countP (fun e => e.2 = v) (cyclicEdges (v₀ :: vs')) =
        List.countP (fun u => u = v)
          ((cyclicEdges (v₀ :: vs')).map Prod.snd) :=
      (List.countP_map (p := fun u => decide (u = v)) (f := Prod.snd)).symm
    rw [hCount, hMap]
    exact (List.perm_append_singleton v₀ vs').countP_eq _

/-- At most two edges are incident to a vertex in general position. -/
theorem length_filter_incident_edges_le {W : Workspace}
    (hGP : W.GeneralPosition) (v : plane) :
    ((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).length ≤ 2 := by
  have hOr := length_filter_or_le (fun e : plane × plane => e.1 = v)
    (fun e => e.2 = v) (edges W)
  have h1 : ((W.allVertices).filter (fun u => u = v)).length ≤ 1 :=
    length_filter_eq_le_one_of_nodup (allVertices_nodup_of_gp hGP) v
  simp only [edges, Workspace.allVertices, List.filter_append,
    List.length_append, List.filter_flatten, List.length_flatten,
    List.map_map, Function.comp_def, length_filter_fst_cyclicEdges,
    length_filter_snd_cyclicEdges] at hOr h1 ⊢
  omega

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

/-- `s` is the maximal upward free extension of `v`: it starts at `v`, its
carrier lies in `F`, and its top endpoint is not in `F`. That the top
endpoint lies on the polygonal boundary is proved separately in
`IsUpExt.top_mem_boundary`. -/
def IsUpExt (W : Workspace) (v : plane) (s : VSeg) : Prop :=
  s.x = v 0 ∧ s.y₁ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
    (!₂[v 0, s.y₂] : plane) ∉ W.freeSpace

/-- `s` is the maximal downward free extension of `v`: it ends at `v`, its
carrier lies in `F`, and its bottom endpoint is not in `F`. That the bottom
endpoint lies on the polygonal boundary is proved separately in
`IsDownExt.bot_mem_boundary`. -/
def IsDownExt (W : Workspace) (v : plane) (s : VSeg) : Prop :=
  s.x = v 0 ∧ s.y₂ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
    (!₂[v 0, s.y₁] : plane) ∉ W.freeSpace

/-- The upward direction at `v` is not blocked: points just above `v` are free. -/
def UpFree (W : Workspace) (v : plane) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, v 1 < y → y < v 1 + ε → (!₂[v 0, y] : plane) ∈ W.freeSpace

/-- The downward direction at `v` is not blocked. -/
def DownFree (W : Workspace) (v : plane) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, v 1 - ε < y → y < v 1 → (!₂[v 0, y] : plane) ∈ W.freeSpace

/-- Supremum of the heights `y` above `v` whose open vertical interval from
`v` stays free. For the constructed extension `upExt`, the top endpoint
lies on the polygonal boundary by `isUpExt_upExt` and
`IsUpExt.top_mem_boundary`. -/
noncomputable def upTop (W : Workspace) (v : plane) : ℝ :=
  sSup {y : ℝ | v 1 < y ∧ ∀ t : ℝ, v 1 < t → t < y → (!₂[v 0, t] : plane) ∈ W.freeSpace}

/-- Infimum of the heights `y` below `v` whose open vertical interval to
`v` stays free. For the constructed extension `downExt`, the bottom
endpoint lies on the polygonal boundary by `isDownExt_downExt` and
`IsDownExt.bot_mem_boundary`. -/
noncomputable def downBot (W : Workspace) (v : plane) : ℝ :=
  sInf {y : ℝ | y < v 1 ∧ ∀ t : ℝ, y < t → t < v 1 → (!₂[v 0, t] : plane) ∈ W.freeSpace}

/-- Free points have y-coordinate below a uniform bound. -/
theorem free_ycoord_bound (W : Workspace) : ∃ R : ℝ, ∀ p ∈ W.freeSpace, p 1 < R := by
  obtain ⟨R, hR⟩ := (isBounded_freeSpace W).subset_ball (0 : plane)
  exact ⟨R, fun p hp => by
    have hmem := hR hp
    rw [Metric.mem_ball, dist_zero_right] at hmem
    calc p 1 ≤ |p 1| := le_abs_self _
    _ ≤ ‖p‖ := (by have h := PiLp.norm_apply_le p 1; rwa [Real.norm_eq_abs] at h)
    _ < R := hmem⟩

/-- Free points have y-coordinate above a uniform bound. -/
theorem free_ycoord_lower (W : Workspace) : ∃ R : ℝ, ∀ p ∈ W.freeSpace, R < p 1 := by
  obtain ⟨R, hR⟩ := (isBounded_freeSpace W).subset_ball (0 : plane)
  exact ⟨-R, fun p hp => by
    have hmem := hR hp
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have h1 : |p 1| ≤ ‖p‖ := (by have h := PiLp.norm_apply_le p 1; rwa [Real.norm_eq_abs] at h)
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
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlt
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
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlt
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

/-- The upward extension from the point `v`; it is a decomposition wall when
`v ∈ W.allVertices`. -/
noncomputable def upExt (W : Workspace) (v : plane) (h : UpFree W v) : VSeg :=
  ⟨v 0, v 1, upTop W v, lt_upTop h⟩

/-- The downward extension from the point `v`; it is a decomposition wall
when `v ∈ W.allVertices`. -/
noncomputable def downExt (W : Workspace) (v : plane) (h : DownFree W v) : VSeg :=
  ⟨v 0, downBot W v, v 1, downBot_lt h⟩

/-- The constructed upward extension is an up-extension. -/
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
    have hpeq : p = (!₂[v 0, p 1] : plane) := (by conv_lhs => rw [mkPoint_eq_self p, hpx])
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
          rw [dist_mkPoint_left, abs_of_pos (sub_pos.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle2 : upTop W v + δ / 2 ≤ upTop W v :=
      le_csSup (upSet_bddAbove W v) hmem
    linarith [hδ]

/-- The constructed downward extension is a down-extension. -/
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
    have hpeq : p = (!₂[v 0, p 1] : plane) := (by conv_lhs => rw [mkPoint_eq_self p, hpx])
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
          rw [dist_mkPoint_left, abs_of_neg (sub_neg.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle2 : downBot W v ≤ downBot W v - δ / 2 :=
      csInf_le (downSet_bddBelow W v) hmem
    linarith [hδ]

/-- Upward freeness is equivalent to the existence of an up-extension. -/
theorem upFree_iff {W : Workspace} {v : plane} : UpFree W v ↔ ∃ s, IsUpExt W v s := by
  constructor
  · intro h
    exact ⟨upExt W v h, isUpExt_upExt h⟩
  · rintro ⟨s, hsx, hsy1, hssub, hstop⟩
    refine ⟨s.y₂ - s.y₁, by have h3 := s.y₁_lt_y₂; linarith, fun y hy1' hy2' => ?_⟩
    have hmem : (!₂[v 0, y] : plane) ∈ s.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨hsx.symm, by rw [hsy1]; exact hy1', by linarith⟩
    exact hssub hmem

/-- Downward freeness is equivalent to the existence of a down-extension. -/
theorem downFree_iff {W : Workspace} {v : plane} : DownFree W v ↔ ∃ s, IsDownExt W v s := by
  constructor
  · intro h
    exact ⟨downExt W v h, isDownExt_downExt h⟩
  · rintro ⟨s, hsx, hsy2, hssub, hsbot⟩
    refine ⟨s.y₂ - s.y₁, by have h3 := s.y₁_lt_y₂; linarith, fun y hy1' hy2' => ?_⟩
    have hmem : (!₂[v 0, y] : plane) ∈ s.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨hsx.symm, by linarith, by rw [hsy2]; exact hy2'⟩
    exact hssub hmem

/-- Up-extensions from the same point are unique. -/
theorem IsUpExt.unique {W : Workspace} {v : plane} {s t : VSeg}
    (hs : IsUpExt W v s) (ht : IsUpExt W v t) : s = t := by
  obtain ⟨hsx, hsy1, hssub, hstop⟩ := hs
  obtain ⟨htx, hty1, htsub, httop⟩ := ht
  have h2 : s.y₂ = t.y₂ := by
    apply le_antisymm
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[v 0, t.y₂] : plane) ∈ s.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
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
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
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

/-- Down-extensions from the same point are unique. -/
theorem IsDownExt.unique {W : Workspace} {v : plane} {s t : VSeg}
    (hs : IsDownExt W v s) (ht : IsDownExt W v t) : s = t := by
  obtain ⟨hsx, hsy2, hssub, hsbot⟩ := hs
  obtain ⟨htx, hty2, htsub, htbot⟩ := ht
  have h1 : s.y₁ = t.y₁ := by
    apply le_antisymm
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[v 0, s.y₁] : plane) ∈ t.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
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
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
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
      rw [VSeg.carrier, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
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
        have hpeq : p = (!₂[v 0, p 1] : plane) := (by conv_lhs => rw [mkPoint_eq_self p, hpx'])
        have hdist : dist p (!₂[v 0, s.y₂] : plane) < δ := by
          rw [hpeq, dist_mkPoint_left, abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle := hmax s' rfl rfl hsub'
    have hcon : s.y₂ + δ / 2 ≤ s.y₂ := hle
    linarith [hδ]

/-- A down-extension is exactly a maximal downward free segment ending at the point. -/
theorem isDownExt_iff_maximal {W : Workspace} {v : plane} {s : VSeg} :
    IsDownExt W v s ↔ s.x = v 0 ∧ s.y₂ = v 1 ∧ s.carrier ⊆ W.freeSpace ∧
      ∀ s' : VSeg, s'.x = v 0 → s'.y₂ = v 1 → s'.carrier ⊆ W.freeSpace → s.y₁ ≤ s'.y₁ := by
  constructor
  · rintro ⟨hsx, hsy2, hssub, hsbot⟩
    refine ⟨hsx, hsy2, hssub, fun s' hx' hy2' hsub' => ?_⟩
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hmem : (!₂[v 0, s.y₁] : plane) ∈ s'.carrier := by
      rw [VSeg.carrier, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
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
        have hpeq : p = (!₂[v 0, p 1] : plane) := (by conv_lhs => rw [mkPoint_eq_self p, hpx'])
        have hdist : dist p (!₂[v 0, s.y₁] : plane) < δ := by
          rw [hpeq, dist_mkPoint_left, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith
        exact hball (Metric.mem_ball.mpr hdist)
    have hle := hmax s' rfl rfl hsub'
    have hcon : s.y₁ ≤ s.y₁ - δ / 2 := hle
    linarith [hδ]

/-- The top endpoint of an up-extension lies on the boundary. -/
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
      rw [VSeg.carrier, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨?_, ?_, ?_⟩
      · exact hsx.symm
      · rw [hsy1]
        have hdle : d ≤ (s.y₂ - s.y₁) / 2 := by
          rw [hddef]
          exact min_le_right _ _
        linarith
      · linarith [hdpos]
    · rw [dist_mkPoint_left]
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

/-- The bottom endpoint of a down-extension lies on the boundary. -/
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
      rw [VSeg.carrier, Set.mem_ofPred_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨?_, ?_, ?_⟩
      · exact hsx.symm
      · linarith [hdpos]
      · rw [hsy2]
        have hdle : d ≤ (s.y₂ - s.y₁) / 2 := by
          rw [hddef]
          exact min_le_right _ _
        linarith
    · rw [dist_mkPoint_left]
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

/-- Under GP the terminal hit of an upward vertex wall lies in an edge's relative interior. -/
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
      rw [heq]
      simp only [Fin.isValue, Matrix.cons_val_zero]
    have heqv : e.2 = v := eq_of_x_eq_of_gp hGP he2mem hv hx
    have hcongr : e.2 1 = v 1 := congrArg (fun p : plane => p 1) heqv
    rw [heq] at hcongr
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcongr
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
        rw [heq]
        simp only [Fin.isValue, Matrix.cons_val_zero]
      have heqv : e.1 = v := eq_of_x_eq_of_gp hGP he1mem hv hx
      have hcongr : e.1 1 = v 1 := congrArg (fun p : plane => p 1) heqv
      rw [heq] at hcongr
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcongr
      have h3 := s.y₁_lt_y₂
      have hfalse : False := by linarith
      exact False.elim hfalse
    · refine ⟨e, he, ?_⟩
      rw [openSegment, Set.mem_ofPred_eq]
      exact ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0),
        hab, heq⟩

/-- In general position, the bottom endpoint of a down-extension from a vertex
lies in the interior of an edge. -/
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
      rw [heq]
      simp only [Fin.isValue, Matrix.cons_val_zero]
    have heqv : e.2 = v := eq_of_x_eq_of_gp hGP he2mem hv hx
    have hcongr : e.2 1 = v 1 := congrArg (fun p : plane => p 1) heqv
    rw [heq] at hcongr
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcongr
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
        rw [heq]
        simp only [Fin.isValue, Matrix.cons_val_zero]
      have heqv : e.1 = v := eq_of_x_eq_of_gp hGP he1mem hv hx
      have hcongr : e.1 1 = v 1 := congrArg (fun p : plane => p 1) heqv
      rw [heq] at hcongr
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcongr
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
/-- The (at most two) extensions from the point `v`, up then down; blocked
directions give none. For `v ∈ W.allVertices` these are the walls at that
vertex. -/
noncomputable def vertexWalls (W : Workspace) (v : plane) : List VSeg :=
  (if h : UpFree W v then [upExt W v h] else []) ++
    (if h : DownFree W v then [downExt W v h] else [])

/-- All walls, vertex by vertex in `allVertices` order. -/
noncomputable def wallList (W : Workspace) : List VSeg :=
  W.allVertices.flatMap (vertexWalls W)

/-- Membership in the extensions from one point, without `dite`. -/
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

/-- Extensions from `v` lie on the vertical line through `v`. -/
theorem vertexWalls_mem_x {W : Workspace} {v : plane} {s : VSeg}
    (hmem : s ∈ vertexWalls W v) : s.x = v 0 := by
  rw [mem_vertexWalls] at hmem
  rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rfl

/-- Membership in the wall list is membership in the wall set. -/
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

/-- The wall list has at most twice as many walls as vertices. -/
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

/-- In general position, the wall list has no duplicates. -/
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

/-- Wall carriers lie in free space. -/
theorem wallSet_carrier_subset {W : Workspace} {s : VSeg} (hs : s ∈ wallSet W) :
    s.carrier ⊆ W.freeSpace := by
  simp only [wallSet, Set.mem_ofPred_eq] at hs
  obtain ⟨v, hv, h | h⟩ := hs
  · exact h.2.2.1
  · exact h.2.2.1

/-- Both endpoints of a wall's open carrier lie outside free space. -/
theorem wallSet_endpoints_not_mem {W : Workspace} {s : VSeg} (hs : s ∈ wallSet W) :
    (!₂[s.x, s.y₁] : plane) ∉ W.freeSpace ∧ (!₂[s.x, s.y₂] : plane) ∉ W.freeSpace := by
  simp only [wallSet, Set.mem_ofPred_eq] at hs
  obtain ⟨v, hv, h | h⟩ := hs
  · obtain ⟨hsx, hsy1, hssub, hstop⟩ := h
    have hvF : v ∉ W.freeSpace := by
      have hmem := mem_boundary_of_mem_allVertices hv
      exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hmem
    constructor
    · rw [hsx, hsy1, (mkPoint_eq_self v).symm]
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
    · rw [hsx, hsy2, (mkPoint_eq_self v).symm]
      exact hvF

/-- Distinct walls are disjoint. -/
theorem wallSet_disjoint {W : Workspace} {s t : VSeg}
    (hs : s ∈ wallSet W) (ht : t ∈ wallSet W) (hne : s ≠ t) :
    Disjoint s.carrier t.carrier := by
  rw [Set.disjoint_left]
  intro p hps hpt
  simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps hpt
  obtain ⟨hpsx, hpsy1, hpsy2⟩ := hps
  obtain ⟨hptx, hpty1, hpty2⟩ := hpt
  have hxx : s.x = t.x := hpsx.symm.trans hptx
  have hsubS := wallSet_carrier_subset hs
  have hsubT := wallSet_carrier_subset ht
  obtain ⟨hsbot, hstop⟩ := wallSet_endpoints_not_mem hs
  obtain ⟨htbot, httop⟩ := wallSet_endpoints_not_mem ht
  have hy1 : s.y₁ = t.y₁ := by
    apply le_antisymm
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[s.x, s.y₁] : plane) ∈ t.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨hxx, hlt, lt_trans hpsy1 hpty2⟩
      exact hsbot (hsubT hmem)
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[t.x, t.y₁] : plane) ∈ s.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨hxx.symm, hlt, lt_trans hpty1 hpsy2⟩
      exact htbot (hsubS hmem)
  have hy2 : s.y₂ = t.y₂ := by
    apply le_antisymm
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[t.x, t.y₂] : plane) ∈ s.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨hxx.symm, lt_trans hpsy1 hpty2, hlt⟩
      exact httop (hsubS hmem)
    · by_contra hlt
      replace hlt := lt_of_not_ge hlt
      have hmem : (!₂[s.x, s.y₂] : plane) ∈ t.carrier := by
        rw [VSeg.carrier, Set.mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨hxx, lt_trans hpty1 hpsy2, hlt⟩
      exact hstop (hsubT hmem)
  cases s
  cases t
  simp_all

end Cslib.Planning.MotionPlanning.VerticalDecomposition
