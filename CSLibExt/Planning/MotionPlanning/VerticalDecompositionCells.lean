/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AnySegmentsIntersect
public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls

/-!
# Vertical decomposition: slices, face cells, and coverage

Vertical slices of free space and the trapezoidal cells of LaValle's
vertical decomposition (Planning Algorithms, Sec. 6.2.2), built from
the vertex walls. This module proves the slice foundations, packages
slab and strip regions between two edges as trapezoidal cells,
enumerates the maximal face strips in a duplicate-free list with
distinct face cells disjoint, proves coverage in general position:
every free-space point lies in a listed face cell or on a vertex
wall, and assembles the listed face cells and the vertex walls into
a trapezoidal decomposition of free space in general position.
A uniform linear bound on the assembled cell count closes the construction.
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning.VerticalDecomposition

open Set
open PolygonalWorkspace VerticalCells

/-- Vertical slice of free space at x-coordinate `x`. -/
def slice (W : Workspace) (x : ℝ) : Set ℝ :=
  {y | (!₂[x, y] : plane) ∈ W.freeSpace}

/-- Membership in a slice unfolds to membership in free space. -/
@[simp]
theorem mem_slice {W x y} :
    y ∈ slice W x ↔ (!₂[x, y] : plane) ∈ W.freeSpace :=
  Iff.rfl

private theorem continuous_slice_line (x : ℝ) :
    Continuous fun y : ℝ => (!₂[x, y] : plane) :=
  (Isometry.of_dist_eq (fun s t => by rw [dist_mkPoint_left, Real.dist_eq])).continuous

/-- Slices of open free space are open, as preimages under a continuous map. -/
theorem isOpen_slice (W : Workspace) (x : ℝ) : IsOpen (slice W x) :=
  IsOpen.preimage (continuous_slice_line x) W.isOpen_freeSpace

/-- Y-coordinate of the line through edge `e` at x-coordinate `x`, via
`Cslib.Algorithms.Lean.Geometry.lineY` on the coordinate pairs. The
geometric reading needs `e.1 0 ≠ e.2 0`; for a vertical edge the formula
totalizes by division-by-zero and returns `e.1 1` at every `x`. -/
noncomputable def edgeY (e : plane × plane) (x : ℝ) : ℝ :=
  Cslib.Algorithms.Lean.Geometry.lineY (e.1 0, e.1 1) (e.2 0, e.2 1) x

/-- `edgeY` unfolds to the two-point interpolation formula. -/
theorem edgeY_eq (e : plane × plane) (x : ℝ) :
    edgeY e x = e.1 1 + (x - e.1 0) * (e.2 1 - e.1 1) / (e.2 0 - e.1 0) := rfl

private theorem lineY_swap {p q : ℝ × ℝ} (h : p.1 ≠ q.1) (x : ℝ) :
    Cslib.Algorithms.Lean.Geometry.lineY q p x
      = Cslib.Algorithms.Lean.Geometry.lineY p q x := by
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h2 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h
  unfold Cslib.Algorithms.Lean.Geometry.lineY
  field_simp
  ring

private theorem segment_mem_coord {a b p : plane} :
    p ∈ segment ℝ a b ↔
      (p 0, p 1) ∈ segment ℝ (a 0, a 1) (b 0, b 1) := by
  have hprod : ∀ θ : ℝ, ((1 - θ) • (a 0, a 1) + θ • (b 0, b 1) : ℝ × ℝ)
      = ((1 - θ) * a 0 + θ * b 0, (1 - θ) * a 1 + θ * b 1) := by
    intro θ
    simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hplane0 : ∀ θ : ℝ, ((1 - θ) • a + θ • b) 0
      = (1 - θ) * a 0 + θ * b 0 := by
    intro θ
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hplane1 : ∀ θ : ℝ, ((1 - θ) • a + θ • b) 1
      = (1 - θ) * a 1 + θ * b 1 := by
    intro θ
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [segment_eq_image, segment_eq_image]
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨θ, hθ, heq⟩
    refine ⟨θ, hθ, ?_⟩
    rw [hprod θ, Prod.mk.injEq]
    have hc0 := congrArg (fun q : plane => q 0) heq
    have hc1 := congrArg (fun q : plane => q 1) heq
    rw [hplane0 θ] at hc0
    rw [hplane1 θ] at hc1
    exact ⟨hc0, hc1⟩
  · rintro ⟨θ, hθ, heq⟩
    refine ⟨θ, hθ, ?_⟩
    have hpair : (1 - θ) * a 0 + θ * b 0 = p 0
        ∧ (1 - θ) * a 1 + θ * b 1 = p 1 := by
      rw [hprod θ, Prod.mk.injEq] at heq
      exact heq
    ext i
    fin_cases i
    · change ((1 - θ) • a + θ • b) 0 = p 0
      rw [hplane0 θ]
      exact hpair.1
    · change ((1 - θ) • a + θ • b) 1 = p 1
      rw [hplane1 θ]
      exact hpair.2

/-- A point lies on a non-vertical segment iff its line equation holds and its
x-coordinate lies between the endpoints. -/
theorem mem_segment_iff_edgeY {e : plane × plane}
    (hne : e.1 0 ≠ e.2 0) {p : plane} :
    p ∈ segment ℝ e.1 e.2 ↔
      p 1 = edgeY e (p 0) ∧
        (e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
          e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0) := by
  rw [segment_mem_coord]
  by_cases hlt : e.1 0 < e.2 0
  · rw [Cslib.Algorithms.Lean.Geometry.mem_segment_iff_lineY hlt]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ⟨h2, h3, h1⟩
      · exact ((not_le_of_gt hlt (le_trans h2 h3)).elim)
  · have hlt' : e.2 0 < e.1 0 :=
      lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    rw [segment_symm,
      Cslib.Algorithms.Lean.Geometry.mem_segment_iff_lineY hlt']
    have hswap : Cslib.Algorithms.Lean.Geometry.lineY (e.2 0, e.2 1)
          (e.1 0, e.1 1) (p 0)
        = Cslib.Algorithms.Lean.Geometry.lineY (e.1 0, e.1 1)
          (e.2 0, e.2 1) (p 0) :=
      lineY_swap hne _
    rw [hswap]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, Or.inr ⟨h1, h2⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ((not_le_of_gt hlt' (le_trans h2 h3)).elim)
      · exact ⟨h2, h3, h1⟩

/-- A point lies on the boundary iff it lies in the closed segment of a
listed outer or hole edge. -/
theorem mem_boundary_iff_exists_edge {W : Workspace} {p : plane} :
    p ∈ boundary W ↔ ∃ e ∈ edges W, p ∈ segment ℝ e.1 e.2 :=
  Iff.rfl

private theorem segment_vertical_coord {e : plane × plane} {p : plane}
    (hvert : e.1 0 = e.2 0) (hmem : p ∈ segment ℝ e.1 e.2) :
    p 0 = e.1 0 := by
  rw [segment_eq_image] at hmem
  simp only [mem_image, mem_Icc] at hmem
  obtain ⟨θ, _, hθ⟩ := hmem
  have h0 : p 0 = (1 - θ) * e.1 0 + θ * e.2 0 := by
    have h := congrArg (fun q : plane => q 0) hθ
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  rw [← hvert] at h0
  linear_combination h0

/-- Frontier points of a slice lie on non-vertical edges at `x`, when no edge
lies on the line at `x`. -/
theorem frontier_slice_subset (W : Workspace) (x : ℝ)
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) :
    frontier (slice W x) ⊆
      {y | ∃ e ∈ edges W,
        y = edgeY e x ∧
          (e.1 0 ≤ x ∧ x ≤ e.2 0 ∨ e.2 0 ≤ x ∧ x ≤ e.1 0)} := by
  intro y hy
  have hcont : Continuous fun y : ℝ => (!₂[x, y] : plane) :=
    continuous_slice_line x
  have hfront : (!₂[x, y] : plane) ∈ frontier W.freeSpace :=
    hcont.frontier_preimage_subset W.freeSpace hy
  have hbound := frontier_freeSpace_subset W hfront
  rw [mem_boundary_iff_exists_edge] at hbound
  obtain ⟨e, he_mem, hseg⟩ := hbound
  have hp0 : (!₂[x, y] : plane) 0 = x := rfl
  have hp1 : (!₂[x, y] : plane) 1 = y := rfl
  have hne : e.1 0 ≠ e.2 0 := by
    intro hcontra
    have hpvert := segment_vertical_coord hcontra hseg
    rw [hp0] at hpvert
    have hx_e := hx e he_mem
    rcases hx_e with h | h
    · exact h hpvert.symm
    · exact h (hcontra ▸ hpvert.symm)
  have hchar := (mem_segment_iff_edgeY hne).mp hseg
  rw [hp0, hp1] at hchar
  obtain ⟨hy_eq, hbounds⟩ := hchar
  exact ⟨e, he_mem, hy_eq, hbounds⟩

/-- When no workspace edge lies on the vertical line at `x`, the frontier of
the slice at `x` is covered by a finset of cardinality at most
`W.vertexCount` (the proof covers it by the edge heights at `x`). -/
theorem exists_finset_frontier_slice (W : Workspace) (x : ℝ)
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) :
    ∃ s : Finset ℝ,
      frontier (slice W x) ⊆ s ∧ s.card ≤ W.vertexCount := by
  classical
  refine ⟨((edges W).map (fun e => edgeY e x)).toFinset, ?_, ?_⟩
  · intro y hy
    have hsub := frontier_slice_subset W x hx hy
    obtain ⟨e, he_mem, hy_eq, _⟩ := hsub
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨e, he_mem, hy_eq.symm⟩)
  · calc ((edges W).map (fun e => edgeY e x)).toFinset.card
        ≤ ((edges W).map (fun e => edgeY e x)).length :=
          List.toFinset_card_le _
      _ = (edges W).length := List.length_map _
      _ = W.vertexCount := length_edges W

/-- Slice frontiers are finite away from edges on the line. -/
theorem finite_frontier_slice (W : Workspace) (x : ℝ)
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) :
    (frontier (slice W x)).Finite := by
  obtain ⟨s, hsub, _⟩ := exists_finset_frontier_slice W x hx
  exact s.finite_toSet.subset hsub

/-- Edges whose open x-range contains `x`. -/
noncomputable def crossingEdges (W : Workspace) (x : ℝ) :
    List (plane × plane) :=
  open Classical in (edges W).filter fun e =>
    decide ((e.1 0 < x ∧ x < e.2 0) ∨ (e.2 0 < x ∧ x < e.1 0))

/-- Membership in `crossingEdges` unfolds to the open-range condition. -/
theorem mem_crossingEdges {W : Workspace} {x : ℝ} {e : plane × plane} :
    e ∈ crossingEdges W x ↔
      e ∈ edges W ∧
        (e.1 0 < x ∧ x < e.2 0 ∨ e.2 0 < x ∧ x < e.1 0) := by
  simp only [crossingEdges, List.mem_filter, decide_eq_true_eq]

/-- The height of a non-vertical edge at the abscissa of one of its
endpoints is that endpoint's height. -/
private theorem edgeY_eq_snd_of_endpoint {e : plane × plane} {v : plane}
    (hnv : e.1 0 ≠ e.2 0) (hend : e.1 = v ∨ e.2 = v) :
    edgeY e (v 0) = v 1 := by
  rcases hend with h | h
  · have h1 : edgeY e (e.1 0) = e.1 1 :=
      Cslib.Algorithms.Lean.Geometry.lineY_left _ _
    rw [h] at h1
    exact h1
  · have hseg : e.2 ∈ segment ℝ e.1 e.2 := right_mem_segment ℝ _ _
    have hchar := (mem_segment_iff_edgeY hnv).mp hseg
    rw [h] at hchar
    exact hchar.1.symm

/-- A closed straddle with no endpoint on the line at `a` is a strict
straddle. -/
private theorem straddle_of_closed_range {e : plane × plane} {a : ℝ}
    (h : e.1 0 ≤ a ∧ a ≤ e.2 0 ∨ e.2 0 ≤ a ∧ a ≤ e.1 0)
    (hne1 : e.1 0 ≠ a) (hne2 : e.2 0 ≠ a) :
    e.1 0 < a ∧ a < e.2 0 ∨ e.2 0 < a ∧ a < e.1 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨lt_of_le_of_ne h1 hne1,
      lt_of_le_of_ne h2 (fun hh => hne2 hh.symm)⟩
  · exact Or.inr ⟨lt_of_le_of_ne h1 hne2,
      lt_of_le_of_ne h2 (fun hh => hne1 hh.symm)⟩

/-- Frontier points of a slice lie on crossing edges at `x`, when no vertex
lies on the line at `x`. -/
theorem frontier_slice_subset_crossing (W : Workspace) (x : ℝ)
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x) :
    frontier (slice W x) ⊆
      (fun e => edgeY e x) '' {e | e ∈ crossingEdges W x} := by
  have hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x :=
    fun e he => Or.inl (hv e.1 (mem_allVertices_of_mem_edges he).1)
  intro y hy
  obtain ⟨e, he_mem, hy_eq, hbounds⟩ := frontier_slice_subset W x hx hy
  have hcross : e ∈ crossingEdges W x := by
    rw [mem_crossingEdges]
    refine ⟨he_mem, ?_⟩
    have hmem := mem_allVertices_of_mem_edges he_mem
    exact straddle_of_closed_range hbounds (hv e.1 hmem.1) (hv e.2 hmem.2)
  exact ⟨e, hcross, hy_eq.symm⟩

/-- The affine map of the line through edge `e`. For a vertical edge there
is no such graph; the formula totalizes to the constant map `e.1 1`, as for
`edgeY`. -/
noncomputable def affineEdge (e : plane × plane) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := e.1 1 + (x - e.1 0) * ((e.2 1 - e.1 1) / (e.2 0 - e.1 0))
  linear := ((e.2 1 - e.1 1) / (e.2 0 - e.1 0)) • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    ring

/-- `affineEdge` agrees with `edgeY` at every `x`. -/
theorem affineEdge_apply (e : plane × plane) (x : ℝ) :
    affineEdge e x = edgeY e x := by
  change e.1 1 + (x - e.1 0) * ((e.2 1 - e.1 1) / (e.2 0 - e.1 0)) = edgeY e x
  rw [edgeY_eq]
  ring

private theorem continuous_affineEdge (e : plane × plane) :
    Continuous ⇑(affineEdge e) :=
  AffineMap.continuous_of_finiteDimensional _

private theorem continuous_edgeY (e : plane × plane) :
    Continuous fun x : ℝ => edgeY e x := by
  have hfun : (fun x : ℝ => edgeY e x) = ⇑(affineEdge e) :=
    funext fun x => (affineEdge_apply e x).symm
  rw [hfun]
  exact continuous_affineEdge e

/-- Trapezoid cell over `[a, b]` between the two edge lines. For a
non-vertical edge the boundary is its supporting line; for a vertical
edge it totalizes to the constant height of the first endpoint, as in
`affineEdge`. -/
noncomputable def slabTrap (a b : ℝ) (eBot eTop : plane × plane)
    (hab : a < b) (h1 : edgeY eBot a ≤ edgeY eTop a)
    (h2 : edgeY eBot b ≤ edgeY eTop b)
    (hnd : edgeY eBot a < edgeY eTop a ∨ edgeY eBot b < edgeY eTop b) :
    VTrap where
  x₁ := a
  x₂ := b
  bot := affineEdge eBot
  top := affineEdge eTop
  x₁_lt_x₂ := hab
  bot_le_top₁ := by simpa only [affineEdge_apply] using h1
  bot_le_top₂ := by simpa only [affineEdge_apply] using h2
  nondegenerate := by simpa only [affineEdge_apply] using hnd

/-- Membership in a slab cell unfolds to the edge-height bounds. -/
theorem mem_slabTrap_carrier {a b : ℝ} {eBot eTop : plane × plane}
    {hab : a < b} {h1 : edgeY eBot a ≤ edgeY eTop a}
    {h2 : edgeY eBot b ≤ edgeY eTop b}
    {hnd : edgeY eBot a < edgeY eTop a ∨ edgeY eBot b < edgeY eTop b}
    {p : plane} :
    p ∈ (slabTrap a b eBot eTop hab h1 h2 hnd).carrier ↔
      a < p 0 ∧ p 0 < b ∧ edgeY eBot (p 0) < p 1 ∧
        p 1 < edgeY eTop (p 0) := by
  simp only [slabTrap, VTrap.carrier, affineEdge_apply, Set.mem_ofPred_eq]

/-- A literal point between the two edge heights at an interior
abscissa lies in the slab strip carrier. -/
private theorem mem_slabTrap_carrier_mk {a b : ℝ}
    {e₁ e₂ : plane × plane}
    {hab : a < b} {h1 : edgeY e₁ a ≤ edgeY e₂ a}
    {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    {x y : ℝ} (hax : a < x) (hxb : x < b)
    (hlo : edgeY e₁ x < y) (hhi : y < edgeY e₂ x) :
    (!₂[x, y] : plane) ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier := by
  rw [mem_slabTrap_carrier]
  have hp0 : ((!₂[x, y] : plane)) 0 = x := rfl
  have hp1 : ((!₂[x, y] : plane)) 1 = y := rfl
  rw [hp0, hp1]
  exact ⟨hax, hxb, hlo, hhi⟩

private theorem edge_mem_outer_or_hole {W : Workspace} {e : plane × plane}
    (h : e ∈ edges W) :
    e ∈ cyclicEdges W.outer.vertices ∨
      ∃ H ∈ W.holes, e ∈ cyclicEdges H.vertices := by
  simp only [edges] at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · rw [List.mem_flatten] at h
    obtain ⟨l, hl, hmem⟩ := h
    rw [List.mem_map] at hl
    obtain ⟨H, hH, heq⟩ := hl
    subst heq
    exact Or.inr ⟨H, hH, hmem⟩

private theorem exists_edgeOcc_of_mem {vs : List plane}
    {e : plane × plane} (h : e ∈ cyclicEdges vs) :
    ∃ i hi, edgeOcc vs i hi = e := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp h
  exact ⟨n.1, n.2, hn⟩

private theorem eq_of_mem_segment_samePoly {W : Workspace} {vs : List plane}
    (hsimple : PolySimple vs) {e₁ e₂ : plane × plane} {i₁ i₂ : ℕ}
    {hi₁ : i₁ < (cyclicEdges vs).length}
    {hi₂ : i₂ < (cyclicEdges vs).length}
    (he₁ : edgeOcc vs i₁ hi₁ = e₁) (he₂ : edgeOcc vs i₂ hi₂ = e₂)
    {p : plane} (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2)
    (hverts : e₁.1 ∈ W.allVertices ∧ e₁.2 ∈ W.allVertices)
    (hpv : p ∉ W.allVertices) : e₁ = e₂ := by
  by_cases hij : i₁ = i₂
  · subst hij
    rw [← he₁, ← he₂]
  · obtain ⟨-, -, -, hpair⟩ := hsimple
    have hconj := hpair i₁ i₂ hi₁ hi₂ hij
    rw [he₁, he₂] at hconj
    obtain ⟨hadj, hnadj⟩ := hconj
    have hfalse_of_adj :
        (∃ q ∈ (({e₁.1, e₁.2} ∩ {e₂.1, e₂.2} : Set plane)),
          segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 = {q}) →
        False := by
      rintro ⟨q, hqmem, hinter⟩
      have hmem : p ∈ segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 :=
        (Set.mem_inter_iff _ _ _).mpr ⟨hp₁, hp₂⟩
      rw [hinter] at hmem
      have hqeq : p = q := Set.mem_singleton_iff.mp hmem
      have hq12 : q = e₁.1 ∨ q = e₁.2 := by
        have h1 : q ∈ ({e₁.1, e₁.2} : Set plane) :=
          ((Set.mem_inter_iff _ _ _).mp hqmem).1
        simpa using h1
      rcases hq12 with rfl | rfl
      · subst hqeq
        exact hpv hverts.1
      · subst hqeq
        exact hpv hverts.2
    have hfalse_of_disj :
        Disjoint (segment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2) →
        False :=
      fun hdisj => (Set.disjoint_left.mp hdisj) hp₁ hp₂
    have hnH := fun h => hfalse_of_adj (hadj h)
    exact (hfalse_of_disj (hnadj hnH)).elim

private theorem outer_hole_segment_false {W : Workspace} {H : Poly}
    (hH : H ∈ W.holes) {e₁ e₂ : plane × plane}
    (hc₁ : e₁ ∈ cyclicEdges W.outer.vertices)
    (hc₂ : e₂ ∈ cyclicEdges H.vertices) {p : plane}
    (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2) : False := by
  have hfront₁ : p ∈ frontier W.outer.region := by
    rw [W.outer.boundary_eq]
    exact ⟨e₁, hc₁, hp₁⟩
  have hfront₂ : p ∈ frontier H.region := by
    rw [H.boundary_eq]
    exact ⟨e₂, hc₂, hp₂⟩
  have hclos : p ∈ closure H.region := frontier_subset_closure hfront₂
  have hinter : p ∈ interior W.outer.region := W.hole_inside H hH hclos
  exact (Set.disjoint_left.mp disjoint_interior_frontier) hinter hfront₁

private theorem eq_of_mem_segment_holes {W : Workspace} {H₁ H₂ : Poly}
    (hH₁ : H₁ ∈ W.holes) (hH₂ : H₂ ∈ W.holes) {e₁ e₂ : plane × plane}
    (hc₁ : e₁ ∈ cyclicEdges H₁.vertices) (hc₂ : e₂ ∈ cyclicEdges H₂.vertices)
    {p : plane} (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2)
    (hverts : e₁.1 ∈ W.allVertices ∧ e₁.2 ∈ W.allVertices)
    (hpv : p ∉ W.allVertices) : e₁ = e₂ := by
  obtain ⟨n₁, hget₁⟩ := List.mem_iff_get.mp hH₁
  obtain ⟨n₂, hget₂⟩ := List.mem_iff_get.mp hH₂
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hlt
  · have hpair :=
      (List.pairwise_iff_get.mp W.holes_disjoint) n₁ n₂ hlt
    rw [hget₁, hget₂] at hpair
    have hdisj : Disjoint (closure H₁.region) (closure H₂.region) := hpair
    have hc₁' : p ∈ closure H₁.region := by
      apply frontier_subset_closure
      rw [H₁.boundary_eq]
      exact ⟨e₁, hc₁, hp₁⟩
    have hc₂' : p ∈ closure H₂.region := by
      apply frontier_subset_closure
      rw [H₂.boundary_eq]
      exact ⟨e₂, hc₂, hp₂⟩
    exact ((Set.disjoint_left.mp hdisj) hc₁' hc₂').elim
  · rw [heq] at hget₁
    rw [hget₁] at hget₂
    rw [← hget₂] at hc₂
    obtain ⟨i₁, hi₁, he₁⟩ := exists_edgeOcc_of_mem hc₁
    obtain ⟨i₂, hi₂, he₂⟩ := exists_edgeOcc_of_mem hc₂
    exact eq_of_mem_segment_samePoly H₁.simple he₁ he₂ hp₁ hp₂ hverts hpv
  · have hpair :=
      (List.pairwise_iff_get.mp W.holes_disjoint) n₂ n₁ hlt
    rw [hget₂, hget₁] at hpair
    have hdisj : Disjoint (closure H₂.region) (closure H₁.region) := hpair
    have hc₁' : p ∈ closure H₁.region := by
      apply frontier_subset_closure
      rw [H₁.boundary_eq]
      exact ⟨e₁, hc₁, hp₁⟩
    have hc₂' : p ∈ closure H₂.region := by
      apply frontier_subset_closure
      rw [H₂.boundary_eq]
      exact ⟨e₂, hc₂, hp₂⟩
    exact ((Set.disjoint_left.mp hdisj.symm) hc₁' hc₂').elim

/-- Two workspace edges whose closed segments meet outside the vertex set
coincide. -/
theorem eq_of_mem_segment_of_notMem_allVertices {W : Workspace}
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ edges W) (h₂ : e₂ ∈ edges W)
    {p : plane} (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2) (hpv : p ∉ W.allVertices) : e₁ = e₂ := by
  have hverts := mem_allVertices_of_mem_edges h₁
  rcases edge_mem_outer_or_hole h₁ with hc₁ | ⟨H₁, hH₁, hc₁⟩
  · rcases edge_mem_outer_or_hole h₂ with hc₂ | ⟨H₂, hH₂, hc₂⟩
    · obtain ⟨i₁, hi₁, he₁⟩ := exists_edgeOcc_of_mem hc₁
      obtain ⟨i₂, hi₂, he₂⟩ := exists_edgeOcc_of_mem hc₂
      exact eq_of_mem_segment_samePoly W.outer.simple he₁ he₂ hp₁ hp₂
        hverts hpv
    · exact (outer_hole_segment_false hH₂ hc₁ hc₂ hp₁ hp₂).elim
  · rcases edge_mem_outer_or_hole h₂ with hc₂ | ⟨H₂, hH₂, hc₂⟩
    · exact (outer_hole_segment_false hH₁ hc₂ hc₁ hp₂ hp₁).elim
    · exact eq_of_mem_segment_holes hH₁ hH₂ hc₁ hc₂ hp₁ hp₂ hverts hpv

/-- Distinct edges crossing `x` have distinct `edgeY` heights at `x`, when
no workspace vertex has abscissa `x`. -/
theorem edgeY_ne_of_mem_crossingEdges {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x) {e₁ e₂ : plane × plane}
    (h₁ : e₁ ∈ crossingEdges W x) (h₂ : e₂ ∈ crossingEdges W x)
    (h₁₂ : e₁ ≠ e₂) : edgeY e₁ x ≠ edgeY e₂ x := by
  rw [mem_crossingEdges] at h₁ h₂
  obtain ⟨he₁, ho₁⟩ := h₁
  obtain ⟨he₂, ho₂⟩ := h₂
  have hnv₁ : e₁.1 0 ≠ e₁.2 0 := by
    rcases ho₁ with ⟨a, b⟩ | ⟨a, b⟩
    · exact ne_of_lt (lt_trans a b)
    · exact ne_of_gt (lt_trans a b)
  have hnv₂ : e₂.1 0 ≠ e₂.2 0 := by
    rcases ho₂ with ⟨a, b⟩ | ⟨a, b⟩
    · exact ne_of_lt (lt_trans a b)
    · exact ne_of_gt (lt_trans a b)
  have hp0 : (!₂[x, edgeY e₁ x] : plane) 0 = x := rfl
  have hp1 : (!₂[x, edgeY e₁ x] : plane) 1 = edgeY e₁ x := rfl
  intro hcontra
  have hclosed₁ :
      e₁.1 0 ≤ x ∧ x ≤ e₁.2 0 ∨ e₁.2 0 ≤ x ∧ x ≤ e₁.1 0 := by
    rcases ho₁ with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨le_of_lt a, le_of_lt b⟩
    · exact Or.inr ⟨le_of_lt a, le_of_lt b⟩
  have hclosed₂ :
      e₂.1 0 ≤ x ∧ x ≤ e₂.2 0 ∨ e₂.2 0 ≤ x ∧ x ≤ e₂.1 0 := by
    rcases ho₂ with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨le_of_lt a, le_of_lt b⟩
    · exact Or.inr ⟨le_of_lt a, le_of_lt b⟩
  have hp₁ : (!₂[x, edgeY e₁ x] : plane) ∈ segment ℝ e₁.1 e₁.2 := by
    rw [mem_segment_iff_edgeY hnv₁, hp1, hp0]
    exact ⟨rfl, hclosed₁⟩
  have hp₂ : (!₂[x, edgeY e₁ x] : plane) ∈ segment ℝ e₂.1 e₂.2 := by
    rw [mem_segment_iff_edgeY hnv₂, hp1, hp0]
    exact ⟨hcontra, hclosed₂⟩
  have hpv : (!₂[x, edgeY e₁ x] : plane) ∉ W.allVertices := by
    intro hmem
    exact hv _ hmem hp0
  exact h₁₂ (eq_of_mem_segment_of_notMem_allVertices he₁ he₂ hp₁ hp₂ hpv)

/-- Critical abscissas of a workspace: the sorted distinct vertex
x-coordinates. -/
noncomputable def critX (W : Workspace) : List ℝ :=
  open Classical in
    (W.allVertices.map fun v => v 0).dedup.insertionSort (· ≤ ·)

/-- Membership in `critX` unfolds to vertex abscissas. -/
theorem mem_critX {W : Workspace} {x : ℝ} :
    x ∈ critX W ↔ ∃ v ∈ W.allVertices, v 0 = x := by
  simp only [critX, List.mem_insertionSort, List.mem_dedup, List.mem_map]

/-- Critical abscissas are pairwise nondecreasing. -/
theorem sorted_critX (W : Workspace) : List.Pairwise (· ≤ ·) (critX W) := by
  unfold critX
  exact List.pairwise_insertionSort _ _

/-- Critical abscissas have no duplicates. -/
theorem nodup_critX (W : Workspace) : (critX W).Nodup := by
  unfold critX
  rw [List.Perm.nodup_iff (List.perm_insertionSort _ _)]
  exact List.nodup_dedup _

private theorem slab_lt_iff {a b : ℝ} {c : ℝ} {x₁ x₂ : ℝ}
    (ha₁ : a < x₁) (hx₁b : x₁ < b) (ha₂ : a < x₂) (hx₂b : x₂ < b)
    (hc : c ≤ a ∨ b ≤ c) :
    (c < x₁ ↔ c < x₂) ∧ (x₁ < c ↔ x₂ < c) := by
  rcases hc with hc | hc
  · constructor
    · exact iff_of_true (lt_of_le_of_lt hc ha₁) (lt_of_le_of_lt hc ha₂)
    · exact iff_of_false (not_lt_of_ge (le_trans hc (le_of_lt ha₁)))
        (not_lt_of_ge (le_trans hc (le_of_lt ha₂)))
  · constructor
    · exact iff_of_false (not_lt_of_ge (le_trans (le_of_lt hx₁b) hc))
        (not_lt_of_ge (le_trans (le_of_lt hx₂b) hc))
    · exact iff_of_true (lt_of_lt_of_le hx₁b hc) (lt_of_lt_of_le hx₂b hc)

/-- No vertex abscissa lies strictly inside a slab. -/
theorem vertex_x_ne_of_slab {W : Workspace} {a b x : ℝ}
    (hax : a < x) (hxb : x < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {v : plane} (hv : v ∈ W.allVertices) : v 0 ≠ x := by
  intro h
  have hsl := hslab v hv
  rw [h] at hsl
  rcases hsl with hsl | hsl <;> linarith

/-- Crossing edges are constant across a slab. -/
theorem crossingEdges_eq_of_slab {W : Workspace} {a b x₁ x₂ : ℝ}
    (ha₁ : a < x₁) (hx₁b : x₁ < b) (ha₂ : a < x₂) (hx₂b : x₂ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) :
    crossingEdges W x₁ = crossingEdges W x₂ := by
  simp only [crossingEdges]
  apply List.filter_congr
  intro e he
  have hverts := mem_allVertices_of_mem_edges he
  have hiff1 := slab_lt_iff ha₁ hx₁b ha₂ hx₂b (hslab e.1 hverts.1)
  have hiff2 := slab_lt_iff ha₁ hx₁b ha₂ hx₂b (hslab e.2 hverts.2)
  have hiff : ((e.1 0 < x₁ ∧ x₁ < e.2 0) ∨ (e.2 0 < x₁ ∧ x₁ < e.1 0)) ↔
      ((e.1 0 < x₂ ∧ x₂ < e.2 0) ∨ (e.2 0 < x₂ ∧ x₂ < e.1 0)) := by
    rw [hiff1.1, hiff2.2, hiff2.1, hiff1.2]
  by_cases h : ((e.1 0 < x₁ ∧ x₁ < e.2 0) ∨ (e.2 0 < x₁ ∧ x₁ < e.1 0))
  · simp only [decide_eq_true h, decide_eq_true (hiff.mp h)]
  · simp only [decide_eq_false h, decide_eq_false (fun hh => h (hiff.mpr hh))]

/-- Edge order is constant across a slab. -/
theorem edgeY_lt_of_slab {W : Workspace} {a b x₁ x₂ : ℝ}
    (ha₁ : a < x₁) (hx₁b : x₁ < b) (ha₂ : a < x₂) (hx₂b : x₂ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₁)
    (h₂ : e₂ ∈ crossingEdges W x₁) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₁ < edgeY e₂ x₁) : edgeY e₁ x₂ < edgeY e₂ x₂ := by
  have hcont : Continuous fun t : ℝ => edgeY e₂ t - edgeY e₁ t :=
    (continuous_edgeY e₂).sub (continuous_edgeY e₁)
  have hne : ∀ t : ℝ, a < t → t < b → edgeY e₁ t ≠ edgeY e₂ t := by
    intro t hat htb
    have heq : crossingEdges W x₁ = crossingEdges W t :=
      crossingEdges_eq_of_slab ha₁ hx₁b hat htb hslab
    have h₁t : e₁ ∈ crossingEdges W t := by
      rw [← heq]
      exact h₁
    have h₂t : e₂ ∈ crossingEdges W t := by
      rw [← heq]
      exact h₂
    have hv : ∀ v ∈ W.allVertices, v 0 ≠ t :=
      fun v hvmem => vertex_x_ne_of_slab hat htb hslab hvmem
    exact edgeY_ne_of_mem_crossingEdges hv h₁t h₂t h₁₂
  have hpos : 0 < edgeY e₂ x₁ - edgeY e₁ x₁ := sub_pos.mpr hlt
  by_contra hcon
  have hle : edgeY e₂ x₂ ≤ edgeY e₁ x₂ := le_of_not_gt hcon
  have hnonpos : edgeY e₂ x₂ - edgeY e₁ x₂ ≤ 0 := sub_nonpos.mpr hle
  have hne₂ : edgeY e₂ x₂ - edgeY e₁ x₂ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hne x₂ ha₂ hx₂b))
  have hneg : edgeY e₂ x₂ - edgeY e₁ x₂ < 0 :=
    lt_of_le_of_ne hnonpos hne₂
  have hmem0 : (0 : ℝ) ∈ Set.Icc (edgeY e₂ x₂ - edgeY e₁ x₂)
      (edgeY e₂ x₁ - edgeY e₁ x₁) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  rcases le_total x₁ x₂ with hle | hle
  · obtain ⟨t, htIcc, hteq⟩ :=
      intermediate_value_Icc' hle hcont.continuousOn hmem0
    have hat : a < t := lt_of_lt_of_le ha₁ htIcc.1
    have htb : t < b := lt_of_le_of_lt htIcc.2 hx₂b
    exact hne t hat htb (sub_eq_zero.mp hteq).symm
  · obtain ⟨t, htIcc, hteq⟩ :=
      intermediate_value_Icc hle hcont.continuousOn hmem0
    have hat : a < t := lt_of_lt_of_le ha₂ htIcc.1
    have htb : t < b := lt_of_le_of_lt htIcc.2 hx₁b
    exact hne t hat htb (sub_eq_zero.mp hteq).symm

/-- Slices of bounded free space are bounded above. -/
theorem bddAbove_slice (W : Workspace) (x : ℝ) : BddAbove (slice W x) := by
  obtain ⟨R, hR⟩ := free_ycoord_bound W
  refine ⟨R, fun y hy => ?_⟩
  exact le_of_lt (hR _ (mem_slice.mp hy))

/-- Slices of bounded free space are bounded below. -/
theorem bddBelow_slice (W : Workspace) (x : ℝ) : BddBelow (slice W x) := by
  obtain ⟨R, hR⟩ := free_ycoord_lower W
  refine ⟨R, fun y hy => ?_⟩
  exact le_of_lt (hR _ (mem_slice.mp hy))

/-- Slice membership agrees at two heights that avoid the frontier and
have no frontier height strictly between them. -/
theorem mem_slice_iff_of_no_frontier_between {W : Workspace} {x y₁ y₂ : ℝ}
    (h₁ : y₁ ∉ frontier (slice W x)) (h₂ : y₂ ∉ frontier (slice W x))
    (hbetween : ∀ h ∈ frontier (slice W x),
      ¬ (y₁ < h ∧ h < y₂) ∧ ¬ (y₂ < h ∧ h < y₁)) :
    (y₁ ∈ slice W x ↔ y₂ ∈ slice W x) := by
  suffices hsymm : ∀ {a b : ℝ}, a ∉ frontier (slice W x) →
      b ∉ frontier (slice W x) →
      (∀ h ∈ frontier (slice W x), ¬ (a < h ∧ h < b) ∧ ¬ (b < h ∧ h < a)) →
      (a ∈ slice W x → b ∈ slice W x) from
    ⟨hsymm h₁ h₂ hbetween,
      hsymm h₂ h₁ (fun h hh => ⟨(hbetween h hh).2, (hbetween h hh).1⟩)⟩
  intro a b ha hb hbet hamem
  have hfront_of : ∀ t : ℝ, t ∈ closure (slice W x) → t ∉ slice W x →
      t ∈ frontier (slice W x) := by
    intro t hcl hns
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl, subset_closure hns⟩
  have hnone : ∀ t ∈ uIcc a b, t ∈ frontier (slice W x) → False := by
    intro t ht hft
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_lt_of_le h1 with rfl | hlt1
      · exact ha hft
      · rcases eq_or_lt_of_le h2 with rfl | hlt2
        · exact hb hft
        · exact ((hbet t hft).1 ⟨hlt1, hlt2⟩).elim
    · rcases eq_or_lt_of_le h1 with rfl | hlt1
      · exact hb hft
      · rcases eq_or_lt_of_le h2 with rfl | hlt2
        · exact ha hft
        · exact ((hbet t hft).2 ⟨hlt1, hlt2⟩).elim
  have hcover : uIcc a b ⊆ slice W x ∪ (closure (slice W x))ᶜ := by
    intro t ht
    by_cases hts : t ∈ slice W x
    · exact Or.inl hts
    · exact Or.inr (fun hcl => hnone t ht (hfront_of t hcl hts))
  have hinter : slice W x ∩ (closure (slice W x))ᶜ ⊆ ∅ := by
    intro t ht
    exact ((ht.2 : t ∉ closure (slice W x)) (subset_closure ht.1)).elim
  have hs : IsPreconnected (uIcc a b) := isPreconnected_uIcc
  have hnu : (uIcc a b ∩ slice W x).Nonempty := ⟨a, left_mem_uIcc, hamem⟩
  by_contra hbmem
  have hbcl : b ∈ (closure (slice W x))ᶜ := fun hcl => hb (hfront_of b hcl hbmem)
  have hnv : (uIcc a b ∩ (closure (slice W x))ᶜ).Nonempty :=
    ⟨b, right_mem_uIcc, hbcl⟩
  obtain ⟨t, -, ht⟩ := hs (slice W x) (closure (slice W x))ᶜ
    (isOpen_slice W x) isClosed_closure.isOpen_compl hcover hnu hnv
  exact Set.notMem_empty t (hinter ht)

/-- Every slice height has a frontier height strictly below it. -/
theorem exists_frontier_lt_of_mem_slice {W : Workspace} {x y : ℝ}
    (hy : y ∈ slice W x) : ∃ h ∈ frontier (slice W x), h < y := by
  obtain ⟨B, hB⟩ := bddBelow_slice W x
  by_contra hcon
  have hge : ∀ h ∈ frontier (slice W x), y ≤ h := fun h hh =>
    le_of_not_gt (fun hlt => hcon ⟨h, hh, hlt⟩)
  have hz_lt_y : min y B - 1 < y := by
    have h1 : min y B ≤ y := min_le_left y B
    linarith
  have hz_lt_B : min y B - 1 < B := by
    have h1 : min y B ≤ B := min_le_right y B
    linarith
  have hz_nmem : min y B - 1 ∉ slice W x := by
    intro hmem
    have hle : B ≤ min y B - 1 := hB hmem
    exact (not_le_of_gt hz_lt_B hle).elim
  have hcl_sub : closure (slice W x) ⊆ Ici B :=
    closure_minimal (fun t ht => hB ht) isClosed_Ici
  have hz_ncl : min y B - 1 ∉ closure (slice W x) := by
    intro hmem
    have hle : B ≤ min y B - 1 := hcl_sub hmem
    exact (not_le_of_gt hz_lt_B hle).elim
  have hz_nfront : min y B - 1 ∉ frontier (slice W x) :=
    fun hmem => hz_ncl (frontier_subset_closure hmem)
  have hy_nfront : y ∉ frontier (slice W x) := fun hmem =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_slice W x))
      hmem hy
  have hbet : ∀ h ∈ frontier (slice W x),
      ¬ (min y B - 1 < h ∧ h < y) ∧ ¬ (y < h ∧ h < min y B - 1) := by
    intro h hh
    have hge' := hge h hh
    constructor
    · rintro ⟨-, hlt⟩
      linarith
    · rintro ⟨hlt1, hlt2⟩
      linarith
  have hiff := mem_slice_iff_of_no_frontier_between hz_nfront hy_nfront hbet
  exact hz_nmem (hiff.mpr hy)

/-- Every slice height has a frontier height strictly above it. -/
theorem exists_frontier_gt_of_mem_slice {W : Workspace} {x y : ℝ}
    (hy : y ∈ slice W x) : ∃ h ∈ frontier (slice W x), y < h := by
  obtain ⟨B, hB⟩ := bddAbove_slice W x
  by_contra hcon
  have hle : ∀ h ∈ frontier (slice W x), h ≤ y := fun h hh =>
    le_of_not_gt (fun hlt => hcon ⟨h, hh, hlt⟩)
  have hz_gt_y : y < max y B + 1 := by
    have h1 : y ≤ max y B := le_max_left y B
    linarith
  have hz_gt_B : B < max y B + 1 := by
    have h1 : B ≤ max y B := le_max_right y B
    linarith
  have hz_nmem : max y B + 1 ∉ slice W x := by
    intro hmem
    have hle' : max y B + 1 ≤ B := hB hmem
    exact (not_le_of_gt hz_gt_B hle').elim
  have hcl_sub : closure (slice W x) ⊆ Iic B :=
    closure_minimal (fun t ht => hB ht) isClosed_Iic
  have hz_ncl : max y B + 1 ∉ closure (slice W x) := by
    intro hmem
    have hle' : max y B + 1 ≤ B := hcl_sub hmem
    exact (not_le_of_gt hz_gt_B hle').elim
  have hz_nfront : max y B + 1 ∉ frontier (slice W x) :=
    fun hmem => hz_ncl (frontier_subset_closure hmem)
  have hy_nfront : y ∉ frontier (slice W x) := fun hmem =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_slice W x))
      hmem hy
  have hbet : ∀ h ∈ frontier (slice W x),
      ¬ (y < h ∧ h < max y B + 1) ∧ ¬ (max y B + 1 < h ∧ h < y) := by
    intro h hh
    have hle' := hle h hh
    constructor
    · rintro ⟨hlt, -⟩
      linarith
    · rintro ⟨hlt1, hlt2⟩
      linarith
  have hiff := mem_slice_iff_of_no_frontier_between hy_nfront hz_nfront hbet
  exact hz_nmem (hiff.mp hy)

/-- When no vertex lies on the line at `x`, every slice height has a
greatest crossing-edge height below it and a least crossing-edge height
above it. -/
theorem exists_consecutive_crossing_around {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x) {y : ℝ} (hy : y ∈ slice W x) :
    ∃ e₁ ∈ crossingEdges W x, ∃ e₂ ∈ crossingEdges W x,
      edgeY e₁ x < y ∧ y < edgeY e₂ x ∧
      (∀ e ∈ crossingEdges W x, edgeY e x < y → edgeY e x ≤ edgeY e₁ x) ∧
      (∀ e ∈ crossingEdges W x, y < edgeY e x → edgeY e₂ x ≤ edgeY e x) := by
  classical
  obtain ⟨hlo, hlo_mem, hlo_lt⟩ := exists_frontier_lt_of_mem_slice hy
  obtain ⟨e₀, he₀, rfl⟩ := frontier_slice_subset_crossing W x hv hlo_mem
  have he₀' : e₀ ∈ crossingEdges W x := he₀
  have hSlow : ((crossingEdges W x).toFinset.filter
      (fun e => edgeY e x < y)).Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₀', hlo_lt⟩⟩
  obtain ⟨e₁, he₁S, hmax⟩ :=
    Finset.exists_max_image _ (fun e => edgeY e x) hSlow
  have he₁ : e₁ ∈ crossingEdges W x :=
    List.mem_toFinset.mp (Finset.mem_filter.mp he₁S).1
  have hlt₁ : edgeY e₁ x < y := (Finset.mem_filter.mp he₁S).2
  have hmax' : ∀ e ∈ crossingEdges W x,
      edgeY e x < y → edgeY e x ≤ edgeY e₁ x := by
    intro e he hlt
    exact hmax e (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hlt⟩)
  obtain ⟨hhi, hhi_mem, hhi_gt⟩ := exists_frontier_gt_of_mem_slice hy
  obtain ⟨e₃, he₃, rfl⟩ := frontier_slice_subset_crossing W x hv hhi_mem
  have he₃' : e₃ ∈ crossingEdges W x := he₃
  have hShi : ((crossingEdges W x).toFinset.filter
      (fun e => y < edgeY e x)).Nonempty :=
    ⟨e₃, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₃', hhi_gt⟩⟩
  obtain ⟨e₂, he₂S, hmin⟩ :=
    Finset.exists_min_image _ (fun e => edgeY e x) hShi
  have he₂ : e₂ ∈ crossingEdges W x :=
    List.mem_toFinset.mp (Finset.mem_filter.mp he₂S).1
  have hlt₂ : y < edgeY e₂ x := (Finset.mem_filter.mp he₂S).2
  have hmin' : ∀ e ∈ crossingEdges W x,
      y < edgeY e x → edgeY e₂ x ≤ edgeY e x := by
    intro e he hlt
    exact hmin e (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hlt⟩)
  exact ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hmax', hmin'⟩

/-- Edge order at the left slab endpoint follows the interior order at `x₀`,
when `x₀` lies strictly inside the slab, no vertex abscissa lies strictly
inside, both edges cross at `x₀`, the edges differ, and the first edge is
strictly below the second at `x₀`. -/
theorem edgeY_le_edgeY_left_of_slab {W : Workspace} {a b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀)
    (h₂ : e₂ ∈ crossingEdges W x₀) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) : edgeY e₁ a ≤ edgeY e₂ a := by
  have hcont : Continuous fun t : ℝ => edgeY e₂ t - edgeY e₁ t :=
    (continuous_edgeY e₂).sub (continuous_edgeY e₁)
  by_contra hcon
  have hcon' : edgeY e₂ a < edgeY e₁ a := not_le.mp hcon
  have hneg : edgeY e₂ a - edgeY e₁ a < 0 := sub_neg.mpr hcon'
  have hpos : 0 < edgeY e₂ x₀ - edgeY e₁ x₀ := sub_pos.mpr hlt
  have hmem0 : (0 : ℝ) ∈ Set.Icc (edgeY e₂ a - edgeY e₁ a)
      (edgeY e₂ x₀ - edgeY e₁ x₀) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  obtain ⟨t, htIcc, hteq⟩ :=
    intermediate_value_Icc (le_of_lt ha₀) hcont.continuousOn hmem0
  have hta : t ≠ a := by
    intro hteq_a
    subst hteq_a
    exact ne_of_lt hneg hteq
  have hat : a < t := lt_of_le_of_ne htIcc.1 (Ne.symm hta)
  have htb : t < b := lt_of_le_of_lt htIcc.2 hx₀b
  have hlt_t :=
    edgeY_lt_of_slab ha₀ hx₀b hat htb hslab h₁ h₂ h₁₂ hlt
  have heq : edgeY e₂ t = edgeY e₁ t := sub_eq_zero.mp hteq
  exact ne_of_lt hlt_t heq.symm

/-- Edge order at the right slab endpoint follows the interior order at `x₀`,
when `x₀` lies strictly inside the slab, no vertex abscissa lies strictly
inside, both edges cross at `x₀`, the edges differ, and the first edge is
strictly below the second at `x₀`. -/
theorem edgeY_le_edgeY_right_of_slab {W : Workspace} {a b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀)
    (h₂ : e₂ ∈ crossingEdges W x₀) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) : edgeY e₁ b ≤ edgeY e₂ b := by
  have hcont : Continuous fun t : ℝ => edgeY e₂ t - edgeY e₁ t :=
    (continuous_edgeY e₂).sub (continuous_edgeY e₁)
  by_contra hcon
  have hcon' : edgeY e₂ b < edgeY e₁ b := not_le.mp hcon
  have hneg : edgeY e₂ b - edgeY e₁ b < 0 := sub_neg.mpr hcon'
  have hpos : 0 < edgeY e₂ x₀ - edgeY e₁ x₀ := sub_pos.mpr hlt
  have hmem0 : (0 : ℝ) ∈ Set.Icc (edgeY e₂ b - edgeY e₁ b)
      (edgeY e₂ x₀ - edgeY e₁ x₀) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  obtain ⟨t, htIcc, hteq⟩ :=
    intermediate_value_Icc' (le_of_lt hx₀b) hcont.continuousOn hmem0
  have htb' : t ≠ b := by
    intro hteq_b
    subst hteq_b
    exact ne_of_lt hneg hteq
  have htb : t < b := lt_of_le_of_ne htIcc.2 htb'
  have hat : a < t := lt_of_lt_of_le ha₀ htIcc.1
  have hlt_t :=
    edgeY_lt_of_slab ha₀ hx₀b hat htb hslab h₁ h₂ h₁₂ hlt
  have heq : edgeY e₂ t = edgeY e₁ t := sub_eq_zero.mp hteq
  exact ne_of_lt hlt_t heq.symm

/-- Weak order at two distinct abscissas with strict order at a third
forces strict order at one of the two: the height difference is
affine, so equality at both would make it identically zero. -/
private theorem edgeY_nondegenerate_of_between {e₁ e₂ : plane × plane}
    {a b x : ℝ} (hab : a ≠ b)
    (hle_a : edgeY e₁ a ≤ edgeY e₂ a) (hle_b : edgeY e₁ b ≤ edgeY e₂ b)
    (hlt : edgeY e₁ x < edgeY e₂ x) :
    edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b := by
  by_contra hcon
  have hcon1 : edgeY e₂ a ≤ edgeY e₁ a :=
    not_lt.mp (fun h => hcon (Or.inl h))
  have hcon2 : edgeY e₂ b ≤ edgeY e₁ b :=
    not_lt.mp (fun h => hcon (Or.inr h))
  have hea : edgeY e₁ a = edgeY e₂ a := le_antisymm hle_a hcon1
  have heb : edgeY e₁ b = edgeY e₂ b := le_antisymm hle_b hcon2
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have heqOn : Set.EqOn ⇑(affineEdge e₁) ⇑(affineEdge e₂) {a, b} := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [affineEdge_apply, affineEdge_apply]
      exact hea
    · rw [affineEdge_apply, affineEdge_apply]
      exact heb
  have hxmem : x ∈ affineSpan ℝ ({a, b} : Set ℝ) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(x - a) / (b - a), ?_⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, smul_eq_mul, vsub_eq_sub]
    field_simp
    ring
  have hx := AffineMap.eqOn_affineSpan heqOn hxmem
  rw [affineEdge_apply, affineEdge_apply] at hx
  exact (ne_of_lt hlt) hx

/-- At least one slab-endpoint order is strict under the interior-order
hypotheses: `x₀` strictly inside the slab, no vertex abscissa strictly
inside, both edges crossing at `x₀`, distinct edges, and strict order
at `x₀`. -/
theorem edgeY_nondegenerate_of_slab {W : Workspace} {a b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀)
    (h₂ : e₂ ∈ crossingEdges W x₀) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) :
    edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b := by
  have hle_a :=
    edgeY_le_edgeY_left_of_slab ha₀ hx₀b hslab h₁ h₂ h₁₂ hlt
  have hle_b :=
    edgeY_le_edgeY_right_of_slab ha₀ hx₀b hslab h₁ h₂ h₁₂ hlt
  exact edgeY_nondegenerate_of_between (ne_of_lt (lt_trans ha₀ hx₀b))
    hle_a hle_b hlt

/-- A slab strip between consecutive crossing edges that meets free space is
contained in free space, when `a < b`, no vertex abscissa lies strictly
inside, `x₀` lies strictly inside, both edges cross at `x₀`, and no crossing
edge lies strictly between them at `x₀`. -/
theorem slabTrap_carrier_subset_of_slab {W : Workspace} {a b : ℝ}
    (hab : a < b) (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} {x₀ : ℝ} (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (hconsec : ∀ e ∈ crossingEdges W x₀,
      ¬ (edgeY e₁ x₀ < edgeY e x₀ ∧ edgeY e x₀ < edgeY e₂ x₀))
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    (hmem : ∃ p ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier,
      p ∈ W.freeSpace) :
    (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace := by
  have hconv : Convex ℝ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier :=
    VTrap.convex_carrier _
  have hfront_of : ∀ q : plane, q ∈ closure W.freeSpace →
      q ∉ W.freeSpace → q ∈ frontier W.freeSpace := by
    intro q hcl hns
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl, subset_closure hns⟩
  have hfront : ∀ q ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier,
      q ∉ frontier W.freeSpace := by
    intro q hqcar hqfront
    rw [mem_slabTrap_carrier] at hqcar
    obtain ⟨haq, hqb, hqlow, hqup⟩ := hqcar
    have hbound := frontier_freeSpace_subset W hqfront
    rw [mem_boundary_iff_exists_edge] at hbound
    obtain ⟨e, he_mem, hseg⟩ := hbound
    have hverts := mem_allVertices_of_mem_edges he_mem
    have hv : ∀ v ∈ W.allVertices, v 0 ≠ q 0 :=
      fun v hvmem => vertex_x_ne_of_slab haq hqb hslab hvmem
    have hne1 : e.1 0 ≠ q 0 := hv e.1 hverts.1
    have hne2 : e.2 0 ≠ q 0 := hv e.2 hverts.2
    have hne : e.1 0 ≠ e.2 0 := by
      intro hcontra
      have hsegv : q ∈ segment ℝ e.1 e.2 := hseg
      rw [segment_eq_image] at hsegv
      simp only [mem_image, mem_Icc] at hsegv
      obtain ⟨θ, _, hθ⟩ := hsegv
      have h0 : q 0 = (1 - θ) * e.1 0 + θ * e.2 0 := by
        have h := congrArg (fun r : plane => r 0) hθ
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
      rw [← hcontra] at h0
      have hqeq : q 0 = e.1 0 := by linear_combination h0
      exact hne1 hqeq.symm
    have hchar := (mem_segment_iff_edgeY hne).mp hseg
    obtain ⟨hq1, hrange⟩ := hchar
    have hcross_q : e ∈ crossingEdges W (q 0) := by
      rw [mem_crossingEdges]
      refine ⟨he_mem, ?_⟩
      exact straddle_of_closed_range hrange hne1 hne2
    have heq : crossingEdges W (q 0) = crossingEdges W x₀ :=
      crossingEdges_eq_of_slab haq hqb ha₀ hx₀b hslab
    have hcross₀ : e ∈ crossingEdges W x₀ := by
      rw [← heq]
      exact hcross_q
    have h1q : e₁ ∈ crossingEdges W (q 0) := by
      rw [heq]
      exact h₁
    have h2q : e₂ ∈ crossingEdges W (q 0) := by
      rw [heq]
      exact h₂
    have hlt1 : edgeY e₁ (q 0) < edgeY e (q 0) := by
      rw [← hq1]
      exact hqlow
    have hlt2 : edgeY e (q 0) < edgeY e₂ (q 0) := by
      rw [← hq1]
      exact hqup
    have h1e : e₁ ≠ e := fun h =>
      ne_of_lt hlt1 (congrArg (fun e' => edgeY e' (q 0)) h)
    have he2 : e ≠ e₂ := fun h =>
      ne_of_lt hlt2 (congrArg (fun e' => edgeY e' (q 0)) h)
    have t1 : edgeY e₁ x₀ < edgeY e x₀ :=
      edgeY_lt_of_slab haq hqb ha₀ hx₀b hslab h1q hcross_q h1e hlt1
    have t2 : edgeY e x₀ < edgeY e₂ x₀ :=
      edgeY_lt_of_slab haq hqb ha₀ hx₀b hslab hcross_q h2q he2 hlt2
    exact hconsec e hcross₀ ⟨t1, t2⟩
  have hcover : (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆
      W.freeSpace ∪ (closure W.freeSpace)ᶜ := by
    intro q hqcar
    by_cases hmem' : q ∈ W.freeSpace
    · exact Or.inl hmem'
    · exact Or.inr (fun hcl => hfront q hqcar (hfront_of q hcl hmem'))
  obtain ⟨p, hpcar, hpfree⟩ := hmem
  have hnu : ((slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ∩
      W.freeSpace).Nonempty :=
    ⟨p, hpcar, hpfree⟩
  have hpre : IsPreconnected
      (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier :=
    hconv.isPreconnected
  by_contra hsub
  rw [Set.not_subset] at hsub
  obtain ⟨q, hqcar, hqnmem⟩ := hsub
  have hqcl : q ∈ (closure W.freeSpace)ᶜ :=
    fun hcl => hfront q hqcar (hfront_of q hcl hqnmem)
  have hnv : ((slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ∩
      (closure W.freeSpace)ᶜ).Nonempty :=
    ⟨q, hqcar, hqcl⟩
  obtain ⟨t, -, ht1, ht2⟩ := hpre W.freeSpace (closure W.freeSpace)ᶜ
    W.isOpen_freeSpace isClosed_closure.isOpen_compl hcover hnu hnv
  exact ht2 (subset_closure ht1)

/-- Every free-space point strictly inside a slab lies in a slab strip
between consecutive crossing edges that is contained in free space, when
`a < b`, no vertex abscissa lies strictly inside, and the point's abscissa
lies strictly inside. -/
theorem exists_slabTrap_mem_of_slab {W : Workspace} {a b : ℝ} (hab : a < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) {p : plane}
    (ha : a < p 0) (hb : p 0 < b) (hp : p ∈ W.freeSpace) :
    ∃ e₁ ∈ crossingEdges W (p 0), ∃ e₂ ∈ crossingEdges W (p 0),
      ∃ (h1 : edgeY e₁ a ≤ edgeY e₂ a) (h2 : edgeY e₁ b ≤ edgeY e₂ b)
        (hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b),
        p ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ∧
        (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace := by
  have hmem_slice : p 1 ∈ slice W (p 0) := by
    rw [mem_slice]
    have hcoord := VerticalCells.mkPoint_eq_self p
    rw [← hcoord]
    exact hp
  have hv : ∀ v ∈ W.allVertices, v 0 ≠ p 0 :=
    fun v hvmem => vertex_x_ne_of_slab ha hb hslab hvmem
  obtain ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hmax, hmin⟩ :=
    exists_consecutive_crossing_around hv hmem_slice
  have hlt : edgeY e₁ (p 0) < edgeY e₂ (p 0) := lt_trans hlt₁ hlt₂
  have h₁₂ : e₁ ≠ e₂ := fun h =>
    ne_of_lt hlt (congrArg (fun e => edgeY e (p 0)) h)
  have h1 : edgeY e₁ a ≤ edgeY e₂ a :=
    edgeY_le_edgeY_left_of_slab ha hb hslab he₁ he₂ h₁₂ hlt
  have h2 : edgeY e₁ b ≤ edgeY e₂ b :=
    edgeY_le_edgeY_right_of_slab ha hb hslab he₁ he₂ h₁₂ hlt
  have hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b :=
    edgeY_nondegenerate_of_slab ha hb hslab he₁ he₂ h₁₂ hlt
  have hconsec : ∀ e ∈ crossingEdges W (p 0),
      ¬ (edgeY e₁ (p 0) < edgeY e (p 0) ∧
        edgeY e (p 0) < edgeY e₂ (p 0)) := by
    intro e he hbet
    obtain ⟨hlow, hup⟩ := hbet
    rcases lt_trichotomy (edgeY e (p 0)) (p 1) with hcmp | hcmp | hcmp
    · have hle := hmax e he hcmp
      exact not_le_of_gt hlow hle
    · have he_mem := mem_crossingEdges.mp he
      have hnv : e.1 0 ≠ e.2 0 := by
        rcases he_mem.2 with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · exact ne_of_lt (lt_trans hr1 hr2)
        · exact ne_of_gt (lt_trans hr1 hr2)
      have hclosed : e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
          e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0 := by
        rcases he_mem.2 with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · exact Or.inl ⟨le_of_lt hr1, le_of_lt hr2⟩
        · exact Or.inr ⟨le_of_lt hr1, le_of_lt hr2⟩
      have hseg : p ∈ segment ℝ e.1 e.2 := by
        rw [mem_segment_iff_edgeY hnv]
        exact ⟨hcmp.symm, hclosed⟩
      have hbound : p ∈ boundary W :=
        mem_boundary_iff_exists_edge.mpr ⟨e, he_mem.1, hseg⟩
      exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
        hbound hp
    · have hle := hmin e he hcmp
      exact not_le_of_gt hup hle
  have hmem_car : p ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier := by
    rw [mem_slabTrap_carrier]
    exact ⟨ha, hb, hlt₁, hlt₂⟩
  refine ⟨e₁, he₁, e₂, he₂, h1, h2, hnd, hmem_car, ?_⟩
  exact slabTrap_carrier_subset_of_slab hab hslab ha hb he₁ he₂
    hconsec ⟨p, hmem_car, hp⟩

/-- Left-slab restriction of a merge slab hypothesis: with `c < b`,
vertex abscissas are at most `a` or at least `c`. -/
private theorem hslab_left_of_merge {W : Workspace} {a c b : ℝ}
    (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0) :
    ∀ v ∈ W.allVertices, v 0 ≤ a ∨ c ≤ v 0 := by
  intro v hv
  rcases hslab v hv with h | h | h
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr (le_trans (le_of_lt hcb) h)

/-- Right-slab restriction of a merge slab hypothesis: with `a < c`,
vertex abscissas are at most `c` or at least `b`. -/
private theorem hslab_right_of_merge {W : Workspace} {a c b : ℝ}
    (hac : a < c)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0) :
    ∀ v ∈ W.allVertices, v 0 ≤ c ∨ b ≤ v 0 := by
  intro v hv
  rcases hslab v hv with h | h | h
  · exact Or.inl (le_trans h (le_of_lt hac))
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h

/-- No vertex abscissa equals a point strictly inside `(a, b)` and off
the critical line, under a merge slab hypothesis. -/
private theorem vertex_x_ne_of_merge {W : Workspace} {a c b x : ℝ}
    (hax : a < x) (hxb : x < b) (hxc : x ≠ c)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {v : plane} (hv : v ∈ W.allVertices) : v 0 ≠ x := by
  intro h
  rcases hslab v hv with hle | heq | hge
  · rw [h] at hle
    exact not_le_of_gt hax hle
  · exact hxc (heq.symm.trans h).symm
  · rw [h] at hge
    exact not_le_of_gt hxb hge

/-- On a segment whose first endpoint lies on the line at `c`, the only
point with abscissa `c` is that endpoint. -/
private theorem mem_segment_at_c_eq_left {c : ℝ} {e : plane × plane}
    {p : plane} (hne : e.1 0 ≠ e.2 0) (h1 : e.1 0 = c)
    (hmem : p ∈ segment ℝ e.1 e.2) (hp0 : p 0 = c) : p = e.1 := by
  rw [segment_eq_image] at hmem
  simp only [mem_image, mem_Icc] at hmem
  obtain ⟨θ, -, hθ⟩ := hmem
  have h0 : p 0 = (1 - θ) * e.1 0 + θ * e.2 0 := by
    have h := congrArg (fun q : plane => q 0) hθ
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have h2ne : e.2 0 ≠ c := fun hh => hne (h1.trans hh.symm)
  have hθ0 : θ = 0 := by
    have hsub : e.2 0 - c ≠ 0 := sub_ne_zero.mpr h2ne
    have heq : θ * (e.2 0 - c) = 0 := by
      rw [h1, hp0] at h0
      linear_combination -h0
    rcases mul_eq_zero.mp heq with h | h
    · exact h
    · exact absurd h hsub
  have hcomb : p = (1 - θ) • e.1 + θ • e.2 := hθ.symm
  rw [hθ0] at hcomb
  simpa using hcomb

/-- On a segment whose second endpoint lies on the line at `c`, the only
point with abscissa `c` is that endpoint. -/
private theorem mem_segment_at_c_eq_right {c : ℝ} {e : plane × plane}
    {p : plane} (hne : e.1 0 ≠ e.2 0) (h2 : e.2 0 = c)
    (hmem : p ∈ segment ℝ e.1 e.2) (hp0 : p 0 = c) : p = e.2 := by
  rw [segment_eq_image] at hmem
  simp only [mem_image, mem_Icc] at hmem
  obtain ⟨θ, -, hθ⟩ := hmem
  have h0 : p 0 = (1 - θ) * e.1 0 + θ * e.2 0 := by
    have h := congrArg (fun q : plane => q 0) hθ
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have h1ne : e.1 0 ≠ c := fun hh => hne (hh.trans h2.symm)
  have hθ1 : θ = 1 := by
    have hsub : e.1 0 - c ≠ 0 := sub_ne_zero.mpr h1ne
    have heq : (1 - θ) * (e.1 0 - c) = 0 := by
      rw [h2, hp0] at h0
      linear_combination -h0
    rcases mul_eq_zero.mp heq with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hsub
  have hcomb : p = (1 - θ) • e.1 + θ • e.2 := hθ.symm
  rw [hθ1] at hcomb
  simpa using hcomb

/-- An edge strictly straddling `c` crosses at every sample strictly
between `a` and `c`, under a merge slab hypothesis. -/
private theorem crossing_of_straddle_c {W : Workspace} {a c b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀c : x₀ < c) (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {e : plane × plane} (he : e ∈ edges W)
    (hstrad : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) :
    e ∈ crossingEdges W x₀ := by
  rw [mem_crossingEdges]
  refine ⟨he, ?_⟩
  have hverts := mem_allVertices_of_mem_edges he
  have hac : a < c := lt_trans ha₀ hx₀c
  rcases hstrad with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he1 : e.1 0 ≤ a := by
      rcases hslab e.1 hverts.1 with h | h | h
      · exact h
      · exact absurd h (ne_of_lt h1)
      · exact absurd (lt_of_le_of_lt h h1) (not_lt_of_ge (le_of_lt hcb))
    have he2 : b ≤ e.2 0 := by
      rcases hslab e.2 hverts.2 with h | h | h
      · exact absurd (lt_of_lt_of_le h2 h) (not_lt_of_ge (le_of_lt hac))
      · exact absurd h (ne_of_gt h2)
      · exact h
    exact Or.inl ⟨lt_of_le_of_lt he1 ha₀,
      lt_of_lt_of_le hx₀c (le_trans (le_of_lt hcb) he2)⟩
  · have he2 : e.2 0 ≤ a := by
      rcases hslab e.2 hverts.2 with h | h | h
      · exact h
      · exact absurd h (ne_of_lt h1)
      · exact absurd (lt_of_le_of_lt h h1) (not_lt_of_ge (le_of_lt hcb))
    have he1 : b ≤ e.1 0 := by
      rcases hslab e.1 hverts.1 with h | h | h
      · exact absurd (lt_of_lt_of_le h2 h) (not_lt_of_ge (le_of_lt hac))
      · exact absurd h (ne_of_gt h2)
      · exact h
    exact Or.inr ⟨lt_of_le_of_lt he2 ha₀,
      lt_of_lt_of_le hx₀c (le_trans (le_of_lt hcb) he1)⟩

/-- An edge crossing at samples on both sides of `c` strictly straddles
`c`. -/
private theorem straddle_c_of_mem_crossingEdges_both {W : Workspace}
    {c x₀ x₁ : ℝ} (hx₀c : x₀ < c) (hc₁ : c < x₁)
    {e : plane × plane} (h₀ : e ∈ crossingEdges W x₀)
    (h₁ : e ∈ crossingEdges W x₁) :
    e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0 := by
  rw [mem_crossingEdges] at h₀ h₁
  obtain ⟨-, h₀⟩ := h₀
  obtain ⟨-, h₁⟩ := h₁
  rcases h₀ with ⟨h01, h02⟩ | ⟨h01, h02⟩ <;>
    rcases h₁ with ⟨h11, h12⟩ | ⟨h11, h12⟩
  · exact Or.inl ⟨lt_trans h01 hx₀c, lt_trans hc₁ h12⟩
  · exact absurd (lt_trans (lt_trans (lt_trans h11 h12) h01) h02)
      (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans (lt_trans h11 h12) h01) h02)
      (lt_irrefl _)
  · exact Or.inr ⟨lt_trans h01 hx₀c, lt_trans hc₁ h12⟩

private theorem eq_endpoint_of_mem_segment_samePoly {vs : List plane}
    (hsimple : PolySimple vs) {e' e : plane × plane} {i' i : ℕ}
    {hi' : i' < (cyclicEdges vs).length}
    {hi : i < (cyclicEdges vs).length}
    (he' : edgeOcc vs i' hi' = e') (heq : edgeOcc vs i hi = e)
    {v : plane} (hfirst : e'.1 = v)
    (hmem' : v ∈ segment ℝ e'.1 e'.2)
    (hmem : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  by_cases hij : i' = i
  · subst hij
    have hee : e' = e := by rw [← he', ← heq]
    have hv : v = e.1 := by rw [← hfirst, hee]
    exact Or.inl hv
  · obtain ⟨-, -, -, hpair⟩ := hsimple
    have hconj := hpair i' i hi' hi hij
    rw [he', heq] at hconj
    obtain ⟨hadj, hnadj⟩ := hconj
    have hAB : (∃ q ∈ (({e'.1, e'.2} ∩ {e.1, e.2} : Set plane)),
        segment ℝ e'.1 e'.2 ∩ segment ℝ e.1 e.2 = {q}) ∨
        Disjoint (segment ℝ e'.1 e'.2) (segment ℝ e.1 e.2) :=
      (Classical.em _).elim (fun h => Or.inl (hadj h))
        (fun h => Or.inr (hnadj h))
    rcases hAB with ⟨q, hqmem, hinter⟩ | hdisj
    · have hmemI : v ∈ segment ℝ e'.1 e'.2 ∩ segment ℝ e.1 e.2 :=
        (Set.mem_inter_iff _ _ _).mpr ⟨hmem', hmem⟩
      rw [hinter] at hmemI
      have hvq : v = q := Set.mem_singleton_iff.mp hmemI
      have hq2 : q ∈ ({e.1, e.2} : Set plane) :=
        ((Set.mem_inter_iff _ _ _).mp hqmem).2
      subst hvq
      simpa using hq2
    · exact ((Set.disjoint_left.mp hdisj) hmem' hmem).elim

private theorem endpoint_of_mem_segment_holes {W : Workspace}
    {H₁ H₂ : Poly} (hH₁ : H₁ ∈ W.holes) (hH₂ : H₂ ∈ W.holes)
    {e' e : plane × plane} (hc' : e' ∈ cyclicEdges H₁.vertices)
    (hc : e ∈ cyclicEdges H₂.vertices) {v : plane}
    (hfirst : e'.1 = v) (hmem' : v ∈ segment ℝ e'.1 e'.2)
    (hmem : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  obtain ⟨n₁, hget₁⟩ := List.mem_iff_get.mp hH₁
  obtain ⟨n₂, hget₂⟩ := List.mem_iff_get.mp hH₂
  rcases lt_trichotomy n₁ n₂ with hlt | heqn | hlt
  · have hpair :=
      (List.pairwise_iff_get.mp W.holes_disjoint) n₁ n₂ hlt
    rw [hget₁, hget₂] at hpair
    have hdisj : Disjoint (closure H₁.region) (closure H₂.region) := hpair
    have hc₁' : v ∈ closure H₁.region := by
      apply frontier_subset_closure
      rw [H₁.boundary_eq]
      exact ⟨e', hc', hmem'⟩
    have hc₂' : v ∈ closure H₂.region := by
      apply frontier_subset_closure
      rw [H₂.boundary_eq]
      exact ⟨e, hc, hmem⟩
    exact ((Set.disjoint_left.mp hdisj) hc₁' hc₂').elim
  · rw [heqn] at hget₁
    rw [hget₁] at hget₂
    rw [← hget₂] at hc
    obtain ⟨i', hi', he'⟩ := exists_edgeOcc_of_mem hc'
    obtain ⟨i, hi, heq⟩ := exists_edgeOcc_of_mem hc
    exact eq_endpoint_of_mem_segment_samePoly H₁.simple he' heq hfirst
      hmem' hmem
  · have hpair :=
      (List.pairwise_iff_get.mp W.holes_disjoint) n₂ n₁ hlt
    rw [hget₂, hget₁] at hpair
    have hdisj : Disjoint (closure H₂.region) (closure H₁.region) := hpair
    have hc₁' : v ∈ closure H₁.region := by
      apply frontier_subset_closure
      rw [H₁.boundary_eq]
      exact ⟨e', hc', hmem'⟩
    have hc₂' : v ∈ closure H₂.region := by
      apply frontier_subset_closure
      rw [H₂.boundary_eq]
      exact ⟨e, hc, hmem⟩
    exact ((Set.disjoint_left.mp hdisj.symm) hc₁' hc₂').elim

/-- A vertex lying on the closed segment of a workspace edge is an
endpoint of that edge. -/
private theorem vertex_mem_segment_eq_endpoint {W : Workspace}
    {e : plane × plane} (he : e ∈ edges W) {v : plane}
    (hv : v ∈ W.allVertices) (hmem : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  simp only [Workspace.allVertices] at hv
  rw [List.mem_append] at hv
  rcases hv with hvout | hvH
  · have hmap := map_fst_cyclicEdges W.outer.vertices
    have hvmem : v ∈ (cyclicEdges W.outer.vertices).map Prod.fst := by
      rw [hmap]
      exact hvout
    obtain ⟨e', he'mem, he'fst⟩ := List.mem_map.mp hvmem
    have hseg' : v ∈ segment ℝ e'.1 e'.2 := by
      rw [← he'fst]
      exact left_mem_segment ℝ _ _
    rcases edge_mem_outer_or_hole he with hcout | ⟨H₂, hH₂, hc₂⟩
    · obtain ⟨i', hi', he'⟩ := exists_edgeOcc_of_mem he'mem
      obtain ⟨i, hi, heq⟩ := exists_edgeOcc_of_mem hcout
      exact eq_endpoint_of_mem_segment_samePoly W.outer.simple he' heq
        he'fst hseg' hmem
    · exact (outer_hole_segment_false hH₂ he'mem hc₂ hseg' hmem).elim
  · rw [List.mem_flatten] at hvH
    obtain ⟨l, hl, hmemH⟩ := hvH
    rw [List.mem_map] at hl
    obtain ⟨H, hH, heqH⟩ := hl
    subst heqH
    have hmap := map_fst_cyclicEdges H.vertices
    have hvmem : v ∈ (cyclicEdges H.vertices).map Prod.fst := by
      rw [hmap]
      exact hmemH
    obtain ⟨e', he'mem, he'fst⟩ := List.mem_map.mp hvmem
    have hseg' : v ∈ segment ℝ e'.1 e'.2 := by
      rw [← he'fst]
      exact left_mem_segment ℝ _ _
    rcases edge_mem_outer_or_hole he with hcout | ⟨H₂, hH₂, hc₂⟩
    · exact (outer_hole_segment_false hH hcout he'mem hmem hseg').elim
    · exact endpoint_of_mem_segment_holes hH hH₂ he'mem hc₂ he'fst hseg'
        hmem

/-- A slab strip between two edges that merge across one critical
abscissa `c` is contained in free space, when the workspace is in
general position, `a < c < b`, every vertex abscissa is at most `a`,
exactly `c`, or at least `b`, the samples satisfy `a < x₀ < c < x₁ < b`,
both edges cross at both samples, no crossing edge lies strictly
between them at either sample, every vertex on the line at `c` lies
weakly outside the strip there, and the strip meets free space. -/
theorem slabTrap_carrier_subset_of_merge {W : Workspace}
    (hGP : W.GeneralPosition) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} {x₀ x₁ : ℝ}
    (ha₀ : a < x₀) (hx₀c : x₀ < c) (hc₁ : c < x₁) (hx₁b : x₁ < b)
    (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (h₁' : e₁ ∈ crossingEdges W x₁) (h₂' : e₂ ∈ crossingEdges W x₁)
    (hconsec : ∀ e ∈ crossingEdges W x₀,
      ¬ (edgeY e₁ x₀ < edgeY e x₀ ∧ edgeY e x₀ < edgeY e₂ x₀))
    (hconsec' : ∀ e ∈ crossingEdges W x₁,
      ¬ (edgeY e₁ x₁ < edgeY e x₁ ∧ edgeY e x₁ < edgeY e₂ x₁))
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    (hmem : ∃ p ∈ (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier,
      p ∈ W.freeSpace) :
    (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier ⊆
      W.freeSpace := by
  have hleft := hslab_left_of_merge hcb hslab
  have hright := hslab_right_of_merge hac hslab
  have hconv : Convex ℝ
      (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier :=
    VTrap.convex_carrier _
  have hfront_of : ∀ q : plane, q ∈ closure W.freeSpace →
      q ∉ W.freeSpace → q ∈ frontier W.freeSpace := by
    intro q hcl hns
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl, subset_closure hns⟩
  have hfront : ∀ q ∈ (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2
      hnd).carrier, q ∉ frontier W.freeSpace := by
    intro q hqcar hqfront
    rw [mem_slabTrap_carrier] at hqcar
    obtain ⟨haq, hqb, hqlow, hqup⟩ := hqcar
    have hbound := frontier_freeSpace_subset W hqfront
    rw [mem_boundary_iff_exists_edge] at hbound
    obtain ⟨e, he_mem, hseg⟩ := hbound
    by_cases hqc : q 0 = c
    · rw [hqc] at hqlow hqup
      have hverts := mem_allVertices_of_mem_edges he_mem
      have hne : e.1 0 ≠ e.2 0 := edge_x_ne_of_gp hGP he_mem
      by_cases he1c : e.1 0 = c
      · have hqeq : q = e.1 :=
          mem_segment_at_c_eq_left hne he1c hseg hqc
        rcases hcrit e.1 hverts.1 he1c with hle | hle
        · rw [hqeq] at hqlow
          exact not_le_of_gt hqlow hle
        · rw [hqeq] at hqup
          exact not_le_of_gt hqup hle
      · by_cases he2c : e.2 0 = c
        · have hqeq : q = e.2 :=
            mem_segment_at_c_eq_right hne he2c hseg hqc
          rcases hcrit e.2 hverts.2 he2c with hle | hle
          · rw [hqeq] at hqlow
            exact not_le_of_gt hqlow hle
          · rw [hqeq] at hqup
            exact not_le_of_gt hqup hle
        · have hchar := (mem_segment_iff_edgeY hne).mp hseg
          obtain ⟨hq1, hrange⟩ := hchar
          rw [hqc] at hq1 hrange
          have hstrad :
              e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0 := by
            exact straddle_of_closed_range hrange he1c he2c
          have he₀ : e ∈ crossingEdges W x₀ :=
            crossing_of_straddle_c ha₀ hx₀c hcb hslab he_mem hstrad
          have hltc1 : edgeY e₁ c < edgeY e c := by
            rw [← hq1]
            exact hqlow
          have hltc2 : edgeY e c < edgeY e₂ c := by
            rw [← hq1]
            exact hqup
          have he1e : e₁ ≠ e := fun h =>
            ne_of_lt hltc1 (congrArg (fun e' => edgeY e' c) h)
          have hee2 : e ≠ e₂ := fun h =>
            ne_of_lt hltc2 (congrArg (fun e' => edgeY e' c) h)
          have hvx₀ : ∀ v ∈ W.allVertices, v 0 ≠ x₀ := fun v hv =>
            vertex_x_ne_of_merge ha₀ (lt_trans hx₀c hcb)
              (ne_of_lt hx₀c) hslab hv
          have hne1e : edgeY e₁ x₀ ≠ edgeY e x₀ :=
            edgeY_ne_of_mem_crossingEdges hvx₀ h₁ he₀ he1e
          have hnee2 : edgeY e x₀ ≠ edgeY e₂ x₀ :=
            edgeY_ne_of_mem_crossingEdges hvx₀ he₀ h₂ hee2
          have t1 : edgeY e₁ x₀ < edgeY e x₀ := by
            by_contra hcon
            have hle : edgeY e x₀ ≤ edgeY e₁ x₀ := le_of_not_gt hcon
            have hlt_rev : edgeY e x₀ < edgeY e₁ x₀ :=
              lt_of_le_of_ne hle hne1e.symm
            have hle_c : edgeY e c ≤ edgeY e₁ c :=
              edgeY_le_edgeY_right_of_slab ha₀ hx₀c hleft he₀ h₁
                he1e.symm hlt_rev
            exact not_le_of_gt hltc1 hle_c
          have t2 : edgeY e x₀ < edgeY e₂ x₀ := by
            by_contra hcon
            have hle : edgeY e₂ x₀ ≤ edgeY e x₀ := le_of_not_gt hcon
            have hlt_rev : edgeY e₂ x₀ < edgeY e x₀ :=
              lt_of_le_of_ne hle hnee2.symm
            have hle_c : edgeY e₂ c ≤ edgeY e c :=
              edgeY_le_edgeY_right_of_slab ha₀ hx₀c hleft h₂ he₀
                hee2.symm hlt_rev
            exact not_le_of_gt hltc2 hle_c
          exact hconsec e he₀ ⟨t1, t2⟩
    · rcases lt_or_gt_of_ne hqc with hltc | hgtc
      · have hverts := mem_allVertices_of_mem_edges he_mem
        have hv : ∀ v ∈ W.allVertices, v 0 ≠ q 0 := fun v hvmem =>
          vertex_x_ne_of_merge haq (lt_trans hltc hcb) hqc hslab
            hvmem
        have hne1 : e.1 0 ≠ q 0 := hv e.1 hverts.1
        have hne2 : e.2 0 ≠ q 0 := hv e.2 hverts.2
        have hne : e.1 0 ≠ e.2 0 := edge_x_ne_of_gp hGP he_mem
        have hchar := (mem_segment_iff_edgeY hne).mp hseg
        obtain ⟨hq1, hrange⟩ := hchar
        have hcross_q : e ∈ crossingEdges W (q 0) := by
          rw [mem_crossingEdges]
          refine ⟨he_mem, ?_⟩
          exact straddle_of_closed_range hrange hne1 hne2
        have heq : crossingEdges W (q 0) = crossingEdges W x₀ :=
          crossingEdges_eq_of_slab haq hltc ha₀ hx₀c hleft
        have hcross₀ : e ∈ crossingEdges W x₀ := by
          rw [← heq]
          exact hcross_q
        have h1q : e₁ ∈ crossingEdges W (q 0) := by
          rw [heq]
          exact h₁
        have h2q : e₂ ∈ crossingEdges W (q 0) := by
          rw [heq]
          exact h₂
        have hlt1 : edgeY e₁ (q 0) < edgeY e (q 0) := by
          rw [← hq1]
          exact hqlow
        have hlt2 : edgeY e (q 0) < edgeY e₂ (q 0) := by
          rw [← hq1]
          exact hqup
        have h1e : e₁ ≠ e := fun h =>
          ne_of_lt hlt1 (congrArg (fun e' => edgeY e' (q 0)) h)
        have he2 : e ≠ e₂ := fun h =>
          ne_of_lt hlt2 (congrArg (fun e' => edgeY e' (q 0)) h)
        have t1 : edgeY e₁ x₀ < edgeY e x₀ :=
          edgeY_lt_of_slab haq hltc ha₀ hx₀c hleft h1q hcross_q
            h1e hlt1
        have t2 : edgeY e x₀ < edgeY e₂ x₀ :=
          edgeY_lt_of_slab haq hltc ha₀ hx₀c hleft hcross_q h2q
            he2 hlt2
        exact hconsec e hcross₀ ⟨t1, t2⟩
      · have hverts := mem_allVertices_of_mem_edges he_mem
        have hv : ∀ v ∈ W.allVertices, v 0 ≠ q 0 := fun v hvmem =>
          vertex_x_ne_of_merge (lt_trans hac hgtc) hqb hqc hslab
            hvmem
        have hne1 : e.1 0 ≠ q 0 := hv e.1 hverts.1
        have hne2 : e.2 0 ≠ q 0 := hv e.2 hverts.2
        have hne : e.1 0 ≠ e.2 0 := edge_x_ne_of_gp hGP he_mem
        have hchar := (mem_segment_iff_edgeY hne).mp hseg
        obtain ⟨hq1, hrange⟩ := hchar
        have hcross_q : e ∈ crossingEdges W (q 0) := by
          rw [mem_crossingEdges]
          refine ⟨he_mem, ?_⟩
          exact straddle_of_closed_range hrange hne1 hne2
        have heq : crossingEdges W (q 0) = crossingEdges W x₁ :=
          crossingEdges_eq_of_slab hgtc hqb hc₁ hx₁b hright
        have hcross₁ : e ∈ crossingEdges W x₁ := by
          rw [← heq]
          exact hcross_q
        have h1q : e₁ ∈ crossingEdges W (q 0) := by
          rw [heq]
          exact h₁'
        have h2q : e₂ ∈ crossingEdges W (q 0) := by
          rw [heq]
          exact h₂'
        have hlt1 : edgeY e₁ (q 0) < edgeY e (q 0) := by
          rw [← hq1]
          exact hqlow
        have hlt2 : edgeY e (q 0) < edgeY e₂ (q 0) := by
          rw [← hq1]
          exact hqup
        have h1e : e₁ ≠ e := fun h =>
          ne_of_lt hlt1 (congrArg (fun e' => edgeY e' (q 0)) h)
        have he2 : e ≠ e₂ := fun h =>
          ne_of_lt hlt2 (congrArg (fun e' => edgeY e' (q 0)) h)
        have t1 : edgeY e₁ x₁ < edgeY e x₁ :=
          edgeY_lt_of_slab hgtc hqb hc₁ hx₁b hright h1q hcross_q
            h1e hlt1
        have t2 : edgeY e x₁ < edgeY e₂ x₁ :=
          edgeY_lt_of_slab hgtc hqb hc₁ hx₁b hright hcross_q h2q
            he2 hlt2
        exact hconsec' e hcross₁ ⟨t1, t2⟩
  have hcover : (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2
      hnd).carrier ⊆ W.freeSpace ∪ (closure W.freeSpace)ᶜ := by
    intro q hqcar
    by_cases hmem' : q ∈ W.freeSpace
    · exact Or.inl hmem'
    · exact Or.inr (fun hcl => hfront q hqcar (hfront_of q hcl hmem'))
  obtain ⟨p, hpcar, hpfree⟩ := hmem
  have hnu : ((slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2
      hnd).carrier ∩ W.freeSpace).Nonempty :=
    ⟨p, hpcar, hpfree⟩
  have hpre : IsPreconnected (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1
      h2 hnd).carrier :=
    hconv.isPreconnected
  by_contra hsub
  rw [Set.not_subset] at hsub
  obtain ⟨q, hqcar, hqnmem⟩ := hsub
  have hqcl : q ∈ (closure W.freeSpace)ᶜ :=
    fun hcl => hfront q hqcar (hfront_of q hcl hqnmem)
  have hnv : ((slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2
      hnd).carrier ∩ (closure W.freeSpace)ᶜ).Nonempty :=
    ⟨q, hqcar, hqcl⟩
  obtain ⟨t, -, ht1, ht2⟩ := hpre W.freeSpace (closure W.freeSpace)ᶜ
    W.isOpen_freeSpace isClosed_closure.isOpen_compl hcover hnu hnv
  exact ht2 (subset_closure ht1)

/-- A slab strip merging across one critical abscissa `c` is disjoint
from every vertex wall, when `a < c < b`, every vertex abscissa is at
most `a`, exactly `c`, or at least `b`, the samples satisfy `x₀ < c < x₁`,
both edges cross at both samples, and every vertex on the line at `c`
lies weakly outside the strip there. -/
theorem slabTrap_carrier_disjoint_wallSet_of_merge {W : Workspace}
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} {x₀ x₁ : ℝ}
    (hx₀c : x₀ < c) (hc₁ : c < x₁)
    (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (h₁' : e₁ ∈ crossingEdges W x₁) (h₂' : e₂ ∈ crossingEdges W x₁)
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b} :
    ∀ s ∈ wallSet W, Disjoint
      (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier
      s.carrier := by
  have hstrad1 : e₁.1 0 < c ∧ c < e₁.2 0 ∨
      e₁.2 0 < c ∧ c < e₁.1 0 :=
    straddle_c_of_mem_crossingEdges_both hx₀c hc₁ h₁ h₁'
  have hstrad2 : e₂.1 0 < c ∧ c < e₂.2 0 ∨
      e₂.2 0 < c ∧ c < e₂.1 0 :=
    straddle_c_of_mem_crossingEdges_both hx₀c hc₁ h₂ h₂'
  have he1mem : e₁ ∈ edges W := (mem_crossingEdges.mp h₁).1
  have he2mem : e₂ ∈ edges W := (mem_crossingEdges.mp h₂).1
  have hne_e1 : e₁.1 0 ≠ e₁.2 0 := by
    rcases hstrad1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ne_of_lt (lt_trans h1 h2)
    · exact ne_of_gt (lt_trans h1 h2)
  have hne_e2 : e₂.1 0 ≠ e₂.2 0 := by
    rcases hstrad2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ne_of_lt (lt_trans h1 h2)
    · exact ne_of_gt (lt_trans h1 h2)
  have hq1seg : (!₂[c, edgeY e₁ c] : plane) ∈
      segment ℝ e₁.1 e₁.2 := by
    rw [mem_segment_iff_edgeY hne_e1]
    refine ⟨rfl, ?_⟩
    have h0 : ((!₂[c, edgeY e₁ c] : plane)) 0 = c := rfl
    rw [h0]
    rcases hstrad1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
    · exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩
  have hq2seg : (!₂[c, edgeY e₂ c] : plane) ∈
      segment ℝ e₂.1 e₂.2 := by
    rw [mem_segment_iff_edgeY hne_e2]
    refine ⟨rfl, ?_⟩
    have h0 : ((!₂[c, edgeY e₂ c] : plane)) 0 = c := rfl
    rw [h0]
    rcases hstrad2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
    · exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩
  have hq1bound : (!₂[c, edgeY e₁ c] : plane) ∈ boundary W :=
    mem_boundary_iff_exists_edge.mpr ⟨e₁, he1mem, hq1seg⟩
  have hq2bound : (!₂[c, edgeY e₂ c] : plane) ∈ boundary W :=
    mem_boundary_iff_exists_edge.mpr ⟨e₂, he2mem, hq2seg⟩
  intro s hs
  simp only [wallSet, Set.mem_ofPred_eq] at hs
  obtain ⟨v, hvmem, hup | hdn⟩ := hs
  · simp only [IsUpExt] at hup
    obtain ⟨hsx, hsy1, hscar, -⟩ := hup
    rw [Set.disjoint_left]
    intro p hpT hps
    rw [mem_slabTrap_carrier] at hpT
    obtain ⟨hap, hpb, hplow, hpup⟩ := hpT
    simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps
    obtain ⟨hp0, hplo, hphi⟩ := hps
    have hpv0 : p 0 = v 0 := hp0.trans hsx
    have hav0 : a < v 0 := by
      rw [← hpv0]
      exact hap
    have hbv0 : v 0 < b := by
      rw [← hpv0]
      exact hpb
    have hv0c : v 0 = c := by
      rcases hslab v hvmem with h | h | h
      · exact absurd h (not_le_of_gt hav0)
      · exact h
      · exact absurd h (not_le_of_gt hbv0)
    have hp0c : p 0 = c := hpv0.trans hv0c
    rw [hp0c] at hplow hpup
    rw [hsy1] at hplo
    rcases hcrit v hvmem hv0c with hle | hle
    · rcases lt_or_eq_of_le hle with hltv | heqv
      · have hq1car : (!₂[c, edgeY e₁ c] : plane) ∈ s.carrier := by
          simp only [VSeg.carrier, Set.mem_ofPred_eq, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          refine ⟨?_, ?_, ?_⟩
          · rw [hsx, hv0c]
          · rw [hsy1]
            exact hltv
          · exact lt_trans hplow hphi
        have hq1free : (!₂[c, edgeY e₁ c] : plane) ∈ W.freeSpace :=
          hscar hq1car
        exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
          hq1bound hq1free
      · have hv_eq : v = (!₂[c, edgeY e₁ c] : plane) := by
          have hcoord := VerticalCells.mkPoint_eq_self v
          rw [hv0c, heqv] at hcoord
          exact hcoord
        have hvseg : v ∈ segment ℝ e₁.1 e₁.2 := by
          rw [hv_eq]
          exact hq1seg
        have hne1 : e₁.1 0 ≠ c := by
          rcases hstrad1 with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact ne_of_lt h1
          · exact ne_of_gt h2
        have hne2 : e₁.2 0 ≠ c := by
          rcases hstrad1 with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact ne_of_gt h2
          · exact ne_of_lt h1
        rcases vertex_mem_segment_eq_endpoint he1mem hvmem hvseg with
          h | h
        · rw [h] at hv0c
          exact hne1 hv0c
        · rw [h] at hv0c
          exact hne2 hv0c
    · exact absurd (lt_of_le_of_lt hle hplo) (not_lt_of_gt hpup)
  · simp only [IsDownExt] at hdn
    obtain ⟨hsx, hsy2, hscar, -⟩ := hdn
    rw [Set.disjoint_left]
    intro p hpT hps
    rw [mem_slabTrap_carrier] at hpT
    obtain ⟨hap, hpb, hplow, hpup⟩ := hpT
    simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps
    obtain ⟨hp0, hplo, hphi⟩ := hps
    have hpv0 : p 0 = v 0 := hp0.trans hsx
    have hav0 : a < v 0 := by
      rw [← hpv0]
      exact hap
    have hbv0 : v 0 < b := by
      rw [← hpv0]
      exact hpb
    have hv0c : v 0 = c := by
      rcases hslab v hvmem with h | h | h
      · exact absurd h (not_le_of_gt hav0)
      · exact h
      · exact absurd h (not_le_of_gt hbv0)
    have hp0c : p 0 = c := hpv0.trans hv0c
    rw [hp0c] at hplow hpup
    rw [hsy2] at hphi
    rcases hcrit v hvmem hv0c with hle | hle
    · exact absurd (lt_of_le_of_lt hle hplow) (not_lt_of_gt hphi)
    · rcases lt_or_eq_of_le hle with hltv | heqv
      · have hq2car : (!₂[c, edgeY e₂ c] : plane) ∈ s.carrier := by
          simp only [VSeg.carrier, Set.mem_ofPred_eq, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          refine ⟨?_, ?_, ?_⟩
          · rw [hsx, hv0c]
          · exact lt_trans hplo hpup
          · rw [hsy2]
            exact hltv
        have hq2free : (!₂[c, edgeY e₂ c] : plane) ∈ W.freeSpace :=
          hscar hq2car
        exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
          hq2bound hq2free
      · have hv_eq : v = (!₂[c, edgeY e₂ c] : plane) := by
          have hcoord := VerticalCells.mkPoint_eq_self v
          rw [hv0c, ← heqv] at hcoord
          exact hcoord
        have hvseg : v ∈ segment ℝ e₂.1 e₂.2 := by
          rw [hv_eq]
          exact hq2seg
        have hne1 : e₂.1 0 ≠ c := by
          rcases hstrad2 with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact ne_of_lt h1
          · exact ne_of_gt h2
        have hne2 : e₂.2 0 ≠ c := by
          rcases hstrad2 with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact ne_of_gt h2
          · exact ne_of_lt h1
        rcases vertex_mem_segment_eq_endpoint he2mem hvmem hvseg with
          h | h
        · rw [h] at hv0c
          exact hne1 hv0c
        · rw [h] at hv0c
          exact hne2 hv0c

/-- A free-space point directly above a vertex on the same vertical line,
with the whole open segment between them free, lies on some vertex wall. -/
theorem exists_mem_wallSet_carrier_of_above {W : Workspace} {p v : plane}
    (hv : v ∈ W.allVertices) (hx : p 0 = v 0) (hlt : v 1 < p 1)
    (hp : p ∈ W.freeSpace)
    (hseg : ∀ t : ℝ, v 1 < t → t < p 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace) :
    ∃ s ∈ wallSet W, p ∈ s.carrier := by
  have hUp : UpFree W v := by
    refine ⟨(p 1 - v 1) / 2, by linarith, fun y hy1 hy2 => ?_⟩
    have hy : y < p 1 := by linarith
    exact hseg y hy1 hy
  have htop : p 1 < upTop W v := by
    have hle : p 1 ≤ upTop W v :=
      le_csSup (upSet_bddAbove W v) ⟨hlt, hseg⟩
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hend : (!₂[v 0, upTop W v] : plane) ∉ W.freeSpace :=
        (isUpExt_upExt hUp).2.2.2
      have hp_eq : p = (!₂[v 0, upTop W v] : plane) := by
        have hcoord := VerticalCells.mkPoint_eq_self p
        rw [hx, heq] at hcoord
        exact hcoord
      rw [hp_eq] at hp
      exact hend hp
  refine ⟨upExt W v hUp, ⟨v, hv, Or.inl (isUpExt_upExt hUp)⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change p 0 = v 0
    exact hx
  · change v 1 < p 1
    exact hlt
  · change p 1 < upTop W v
    exact htop

/-- A free-space point directly below a vertex on the same vertical line,
with the whole open segment between them free, lies on some vertex wall. -/
theorem exists_mem_wallSet_carrier_of_below {W : Workspace} {p v : plane}
    (hv : v ∈ W.allVertices) (hx : p 0 = v 0) (hlt : p 1 < v 1)
    (hp : p ∈ W.freeSpace)
    (hseg : ∀ t : ℝ, p 1 < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace) :
    ∃ s ∈ wallSet W, p ∈ s.carrier := by
  have hDown : DownFree W v := by
    refine ⟨(v 1 - p 1) / 2, by linarith, fun y hy1 hy2 => ?_⟩
    have hy : p 1 < y := by linarith
    exact hseg y hy hy2
  have hbot : downBot W v < p 1 := by
    have hge : downBot W v ≤ p 1 :=
      csInf_le (downSet_bddBelow W v) ⟨hlt, hseg⟩
    rcases lt_or_eq_of_le hge with h | heq
    · exact h
    · exfalso
      have hend : (!₂[v 0, downBot W v] : plane) ∉ W.freeSpace :=
        (isDownExt_downExt hDown).2.2.2
      have hp_eq : p = (!₂[v 0, downBot W v] : plane) := by
        have hcoord := VerticalCells.mkPoint_eq_self p
        rw [hx, ← heq] at hcoord
        exact hcoord
      rw [hp_eq] at hp
      exact hend hp
  refine ⟨downExt W v hDown, ⟨v, hv, Or.inr (isDownExt_downExt hDown)⟩,
    ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change p 0 = v 0
    exact hx
  · change downBot W v < p 1
    exact hbot
  · change p 1 < v 1
    exact hlt

/-- Slab between consecutive critical abscissas: both endpoints are
critical, ordered, with no critical abscissa strictly between them. -/
def IsSlab (W : Workspace) (a b : ℝ) : Prop :=
  a ∈ critX W ∧ b ∈ critX W ∧ a < b ∧
    ∀ c ∈ critX W, ¬ (a < c ∧ c < b)

/-- Two edges are consecutive and free at `x`: both cross at `x`, they
differ, the first lies strictly below the second, no crossing edge lies
strictly between them, and some free height lies strictly between. -/
def ConsecFreeAt (W : Workspace) (e₁ e₂ : plane × plane) (x : ℝ) : Prop :=
  e₁ ∈ crossingEdges W x ∧ e₂ ∈ crossingEdges W x ∧
    e₁ ≠ e₂ ∧ edgeY e₁ x < edgeY e₂ x ∧
    (∀ e ∈ crossingEdges W x,
      ¬ (edgeY e₁ x < edgeY e x ∧ edgeY e x < edgeY e₂ x)) ∧
    ∃ y ∈ slice W x, edgeY e₁ x < y ∧ y < edgeY e₂ x

/-- Strip condition over `[a, b]`: the endpoints are critical and ordered,
the edges are consecutive and free at every non-critical interior point,
and every vertex on an interior critical line lies weakly outside. -/
def StripCond (W : Workspace) (e₁ e₂ : plane × plane) (a b : ℝ) : Prop :=
  a ∈ critX W ∧ b ∈ critX W ∧ a < b ∧
    (∀ x : ℝ, a < x → x < b → x ∉ critX W → ConsecFreeAt W e₁ e₂ x) ∧
    ∀ c ∈ critX W, a < c → c < b → ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1

/-- A slab has no vertex abscissa strictly inside it. -/
theorem vertex_outside_of_isSlab {W : Workspace} {a b : ℝ} (h : IsSlab W a b) :
    ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0 := by
  obtain ⟨-, -, -, hnone⟩ := h
  intro v hv
  by_cases hle : v 0 ≤ a
  · exact Or.inl hle
  · by_cases hle' : b ≤ v 0
    · exact Or.inr hle'
    · have hlt1 : a < v 0 := lt_of_not_ge hle
      have hlt2 : v 0 < b := lt_of_not_ge hle'
      have hmem : v 0 ∈ critX W := mem_critX.mpr ⟨v, hv, rfl⟩
      exact (hnone _ hmem ⟨hlt1, hlt2⟩).elim

/-- Vertex abscissas against two adjacent slabs: at most the left end,
exactly the middle, or at least the right end. -/
private theorem vertex_outside_of_isSlab_pair {W : Workspace}
    {a c b : ℝ} (hL : IsSlab W a c) (hR : IsSlab W c b) :
    ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0 := by
  intro v hv
  rcases vertex_outside_of_isSlab hL v hv with h1 | h1
  · exact Or.inl h1
  · rcases vertex_outside_of_isSlab hR v hv with h2 | h2
    · exact Or.inr (Or.inl (le_antisymm h2 h1))
    · exact Or.inr (Or.inr h2)

/-- Some height strictly between the two edge heights at an interior
abscissa of a slab strip lies in the slice there, when the strip
carrier is contained in free space and the lower edge is strictly
below the upper edge there. -/
private theorem exists_height_mem_slice_of_carrier_subset {W : Workspace}
    {a b : ℝ} {e₁ e₂ : plane × plane} {x : ℝ}
    {hab : a < b} {h1 : edgeY e₁ a ≤ edgeY e₂ a}
    {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    (hsub : (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace)
    (hax : a < x) (hxb : x < b) (hlt : edgeY e₁ x < edgeY e₂ x) :
    ∃ y ∈ slice W x, edgeY e₁ x < y ∧ y < edgeY e₂ x := by
  have hmid1 : edgeY e₁ x < (edgeY e₁ x + edgeY e₂ x) / 2 := by linarith
  have hmid2 : (edgeY e₁ x + edgeY e₂ x) / 2 < edgeY e₂ x := by linarith
  have hcar : ((!₂[x, (edgeY e₁ x + edgeY e₂ x) / 2] : plane)) ∈
      (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier :=
    mem_slabTrap_carrier_mk hax hxb hmid1 hmid2
  have hmemx : (edgeY e₁ x + edgeY e₂ x) / 2 ∈ slice W x :=
    mem_slice.mpr (hsub hcar)
  exact ⟨_, hmemx, hmid1, hmid2⟩

/-- Consecutiveness and freeness propagate across a slab: a witness at one
interior point gives the same at every interior point. -/
theorem consecFreeAt_of_isSlab {W : Workspace} {a b : ℝ}
    (hslab : IsSlab W a b) {e₁ e₂ : plane × plane} {x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b) (h : ConsecFreeAt W e₁ e₂ x₀)
    {x : ℝ} (hax : a < x) (hxb : x < b) :
    ConsecFreeAt W e₁ e₂ x := by
  obtain ⟨h₁₀, h₂₀, h₁₂, hlt₀, hconsec₀, y₀, hy₀mem, hy₀lo, hy₀hi⟩ := h
  have hslab' : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0 :=
    vertex_outside_of_isSlab hslab
  have heq : crossingEdges W x₀ = crossingEdges W x :=
    crossingEdges_eq_of_slab ha₀ hx₀b hax hxb hslab'
  have h₁ : e₁ ∈ crossingEdges W x := by
    rw [← heq]
    exact h₁₀
  have h₂ : e₂ ∈ crossingEdges W x := by
    rw [← heq]
    exact h₂₀
  have hlt : edgeY e₁ x < edgeY e₂ x :=
    edgeY_lt_of_slab ha₀ hx₀b hax hxb hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have hconsec : ∀ e ∈ crossingEdges W x,
      ¬ (edgeY e₁ x < edgeY e x ∧ edgeY e x < edgeY e₂ x) := by
    intro e he hbet
    obtain ⟨hlow, hup⟩ := hbet
    have he₀ : e ∈ crossingEdges W x₀ := by
      rw [heq]
      exact he
    have hv : ∀ v ∈ W.allVertices, v 0 ≠ x₀ :=
      fun v hvmem => vertex_x_ne_of_slab ha₀ hx₀b hslab' hvmem
    have hne1 : e ≠ e₁ := fun hcon =>
      ne_of_lt hlow (congrArg (fun e' => edgeY e' x) hcon).symm
    have hne2 : e ≠ e₂ := fun hcon =>
      ne_of_lt hup (congrArg (fun e' => edgeY e' x) hcon)
    rcases lt_trichotomy (edgeY e x₀) (edgeY e₁ x₀) with hcmp | hcmp | hcmp
    · have hmove : edgeY e x < edgeY e₁ x :=
        edgeY_lt_of_slab ha₀ hx₀b hax hxb hslab' he₀ h₁₀ hne1 hcmp
      exact (not_lt_of_ge (le_of_lt hlow) hmove).elim
    · exact (edgeY_ne_of_mem_crossingEdges hv he₀ h₁₀ hne1 hcmp).elim
    · rcases lt_trichotomy (edgeY e x₀) (edgeY e₂ x₀) with
        hcmp2 | hcmp2 | hcmp2
      · exact hconsec₀ e he₀ ⟨hcmp, hcmp2⟩
      · exact (edgeY_ne_of_mem_crossingEdges hv he₀ h₂₀ hne2 hcmp2).elim
      · have hmove : edgeY e₂ x < edgeY e x :=
          edgeY_lt_of_slab ha₀ hx₀b hax hxb hslab' h₂₀ he₀ hne2.symm hcmp2
        exact (not_lt_of_ge (le_of_lt hup) hmove).elim
  obtain ⟨-, -, hab, -⟩ := hslab
  have h1 : edgeY e₁ a ≤ edgeY e₂ a :=
    edgeY_le_edgeY_left_of_slab ha₀ hx₀b hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have h2 : edgeY e₁ b ≤ edgeY e₂ b :=
    edgeY_le_edgeY_right_of_slab ha₀ hx₀b hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b :=
    edgeY_nondegenerate_of_slab ha₀ hx₀b hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have hcar0 : (!₂[x₀, y₀] : plane) ∈
      (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier :=
    mem_slabTrap_carrier_mk ha₀ hx₀b hy₀lo hy₀hi
  have hfree0 : (!₂[x₀, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀mem
  have hsub : (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace :=
    slabTrap_carrier_subset_of_slab hab hslab' ha₀ hx₀b h₁₀ h₂₀ hconsec₀
      ⟨_, hcar0, hfree0⟩
  have hfree : ∃ y ∈ slice W x, edgeY e₁ x < y ∧ y < edgeY e₂ x :=
    exists_height_mem_slice_of_carrier_subset hsub hax hxb hlt
  exact ⟨h₁, h₂, h₁₂, hlt, hconsec, hfree⟩

/-- A slab with a consecutive-free witness at one interior point satisfies
the strip condition over the whole slab. -/
theorem stripCond_of_isSlab {W : Workspace} {a b : ℝ}
    (hslab : IsSlab W a b) {e₁ e₂ : plane × plane} {x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b) (h : ConsecFreeAt W e₁ e₂ x₀) :
    StripCond W e₁ e₂ a b := by
  have hinter : ∀ x : ℝ, a < x → x < b → x ∉ critX W →
      ConsecFreeAt W e₁ e₂ x :=
    fun x hax hxb _ => consecFreeAt_of_isSlab hslab ha₀ hx₀b h hax hxb
  obtain ⟨ha, hb, hab, hnone⟩ := hslab
  refine ⟨ha, hb, hab, hinter, ?_⟩
  intro c hc hac hcb _ _ _
  exact (hnone c hc ⟨hac, hcb⟩).elim

/-- The strip condition extends right across a neighboring slab, given a
consecutive-free witness there and the vertex condition at `b`. -/
theorem stripCond_extend_right {W : Workspace} {e₁ e₂ : plane × plane}
    {a b b' : ℝ} (h : StripCond W e₁ e₂ a b) (hslab : IsSlab W b b')
    {x₁ : ℝ} (hb₁ : b < x₁) (hx₁b : x₁ < b')
    (hc : ConsecFreeAt W e₁ e₂ x₁)
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = b → v 1 ≤ edgeY e₁ b ∨ edgeY e₂ b ≤ v 1) :
    StripCond W e₁ e₂ a b' := by
  obtain ⟨ha, hb, hab, hinter, hbound⟩ := h
  obtain ⟨hb_mem, hb'_mem, hbb', hnone⟩ := hslab
  refine ⟨ha, hb'_mem, lt_trans hab hbb', ?_, ?_⟩
  · intro x hax hxb' hxnc
    rcases lt_trichotomy x b with hlt | heq | hgt
    · exact hinter x hax hlt hxnc
    · subst heq
      exact absurd hb hxnc
    · exact consecFreeAt_of_isSlab ⟨hb_mem, hb'_mem, hbb', hnone⟩ hb₁ hx₁b
        hc hgt hxb'
  · intro c hc hac hcb' v hvmem hvc
    rcases lt_trichotomy c b with hlt | heq | hgt
    · exact hbound c hc hac hlt v hvmem hvc
    · subst heq
      exact hcrit v hvmem hvc
    · exact (hnone c hc ⟨hgt, hcb'⟩).elim

/-- The strip condition extends left across a neighboring slab, given a
consecutive-free witness there and the vertex condition at `a`. -/
theorem stripCond_extend_left {W : Workspace} {e₁ e₂ : plane × plane}
    {a' a b : ℝ} (h : StripCond W e₁ e₂ a b) (hslab : IsSlab W a' a)
    {x₀ : ℝ} (ha₀ : a' < x₀) (hx₀a : x₀ < a)
    (hc : ConsecFreeAt W e₁ e₂ x₀)
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = a → v 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v 1) :
    StripCond W e₁ e₂ a' b := by
  obtain ⟨ha, hb, hab, hinter, hbound⟩ := h
  obtain ⟨ha'_mem, ha_mem, haa', hnone⟩ := hslab
  refine ⟨ha'_mem, hb, lt_trans haa' hab, ?_, ?_⟩
  · intro x hax' hxb hxnc
    rcases lt_trichotomy x a with hlt | heq | hgt
    · exact consecFreeAt_of_isSlab ⟨ha'_mem, ha_mem, haa', hnone⟩ ha₀ hx₀a
        hc hax' hlt
    · subst heq
      exact absurd ha hxnc
    · exact hinter x hgt hxb hxnc
  · intro c hc hac' hcb v hvmem hvc
    rcases lt_trichotomy c a with hlt | heq | hgt
    · exact (hnone c hc ⟨hac', hlt⟩).elim
    · subst heq
      exact hcrit v hvmem hvc
    · exact hbound c hc hgt hcb v hvmem hvc

/-- There is a slab starting at `a`: the least critical abscissa in
`(a, b]` has no critical abscissa strictly between `a` and it. -/
theorem exists_isSlab_right {W : Workspace} {a b : ℝ}
    (ha : a ∈ critX W) (hb : b ∈ critX W) (hab : a < b) :
    ∃ a₁, IsSlab W a a₁ ∧ a₁ ≤ b := by
  classical
  have hne : ((critX W).toFinset.filter fun c => a < c ∧ c ≤ b).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, hab, le_rfl⟩⟩
  obtain ⟨a₁, ha₁S, hmin⟩ := Finset.exists_min_image _ id hne
  have ha₁mem : a₁ ∈ critX W :=
    List.mem_toFinset.mp (Finset.mem_filter.mp ha₁S).1
  have haa₁ : a < a₁ := (Finset.mem_filter.mp ha₁S).2.1
  have ha₁b : a₁ ≤ b := (Finset.mem_filter.mp ha₁S).2.2
  refine ⟨a₁, ⟨ha, ha₁mem, haa₁, ?_⟩, ha₁b⟩
  intro c hc hbet
  obtain ⟨hlt1, hlt2⟩ := hbet
  have hcS : c ∈ (critX W).toFinset.filter fun c => a < c ∧ c ≤ b :=
    Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hc, hlt1, le_trans (le_of_lt hlt2) ha₁b⟩
  have hle : a₁ ≤ c := hmin c hcS
  exact (not_le_of_gt hlt2) hle

/-- There is a slab ending at `b`: the greatest critical abscissa in
`[a, b)` has no critical abscissa strictly between it and `b`. -/
theorem exists_isSlab_left {W : Workspace} {a b : ℝ}
    (ha : a ∈ critX W) (hb : b ∈ critX W) (hab : a < b) :
    ∃ b₁, IsSlab W b₁ b ∧ a ≤ b₁ := by
  classical
  have hne : ((critX W).toFinset.filter fun c => a ≤ c ∧ c < b).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, le_rfl, hab⟩⟩
  obtain ⟨b₁, hb₁S, hmax⟩ := Finset.exists_max_image _ id hne
  have hb₁mem : b₁ ∈ critX W :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hb₁S).1
  have hab₁ : a ≤ b₁ := (Finset.mem_filter.mp hb₁S).2.1
  have hb₁b : b₁ < b := (Finset.mem_filter.mp hb₁S).2.2
  refine ⟨b₁, ⟨hb₁mem, hb, hb₁b, ?_⟩, hab₁⟩
  intro c hc hbet
  obtain ⟨hlt1, hlt2⟩ := hbet
  have hcS : c ∈ (critX W).toFinset.filter fun c => a ≤ c ∧ c < b :=
    Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hc, le_trans hab₁ (le_of_lt hlt1), hlt2⟩
  have hle : c ≤ b₁ := hmax c hcS
  exact (not_le_of_gt hlt1) hle

/-- A strip extending right from `a` has a maximal right endpoint: the
greatest critical abscissa whose strip condition from `a` holds. -/
theorem exists_max_stripCond_right {W : Workspace}
    {e₁ e₂ : plane × plane} {a : ℝ}
    (h : ∃ b, StripCond W e₁ e₂ a b) :
    ∃ b, StripCond W e₁ e₂ a b ∧
      ∀ b'', StripCond W e₁ e₂ a b'' → b'' ≤ b := by
  classical
  obtain ⟨b₀, hb₀⟩ := h
  have hb₀mem : b₀ ∈ critX W := hb₀.2.1
  have hne : ((critX W).toFinset.filter
      fun c => StripCond W e₁ e₂ a c).Nonempty :=
    ⟨b₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb₀mem, hb₀⟩⟩
  obtain ⟨b, hbS, hmax⟩ := Finset.exists_max_image _ id hne
  have hbcond : StripCond W e₁ e₂ a b :=
    (Finset.mem_filter.mp hbS).2
  refine ⟨b, hbcond, ?_⟩
  intro b'' hb''
  have hb''mem : b'' ∈ critX W := hb''.2.1
  have hb''S : b'' ∈ (critX W).toFinset.filter
      fun c => StripCond W e₁ e₂ a c :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb''mem, hb''⟩
  have hle : b'' ≤ b := hmax b'' hb''S
  exact hle

/-- A strip extending left to `b` has a minimal left endpoint: the least
critical abscissa whose strip condition to `b` holds. -/
theorem exists_min_stripCond_left {W : Workspace}
    {e₁ e₂ : plane × plane} {b : ℝ}
    (h : ∃ a, StripCond W e₁ e₂ a b) :
    ∃ a, StripCond W e₁ e₂ a b ∧
      ∀ a'', StripCond W e₁ e₂ a'' b → a ≤ a'' := by
  classical
  obtain ⟨a₀, ha₀⟩ := h
  have ha₀mem : a₀ ∈ critX W := ha₀.1
  have hne : ((critX W).toFinset.filter
      fun c => StripCond W e₁ e₂ c b).Nonempty :=
    ⟨a₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha₀mem, ha₀⟩⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image _ id hne
  have hacond : StripCond W e₁ e₂ a b :=
    (Finset.mem_filter.mp haS).2
  refine ⟨a, hacond, ?_⟩
  intro a'' ha''
  have ha''mem : a'' ∈ critX W := ha''.1
  have ha''S : a'' ∈ (critX W).toFinset.filter
      fun c => StripCond W e₁ e₂ c b :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha''mem, ha''⟩
  have hle : a ≤ a'' := hmin a'' ha''S
  exact hle

/-- The strip condition forces weak edge order at both endpoints and strict
order at one of them, sampled from the midpoint of an end slab. -/
theorem stripCond_endpoint_orders {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : StripCond W e₁ e₂ a b) :
    edgeY e₁ a ≤ edgeY e₂ a ∧ edgeY e₁ b ≤ edgeY e₂ b ∧
      (edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b) := by
  obtain ⟨ha, hb, hab, hinter, -⟩ := h
  obtain ⟨a₁, hslab_a, ha₁b⟩ := exists_isSlab_right ha hb hab
  have haa₁ : a < a₁ := hslab_a.2.2.1
  have hnone_a : ∀ c ∈ critX W, ¬ (a < c ∧ c < a₁) := hslab_a.2.2.2
  have ham : a < (a + a₁) / 2 := by linarith
  have hma₁ : (a + a₁) / 2 < a₁ := by linarith
  have hmb : (a + a₁) / 2 < b := lt_of_lt_of_le hma₁ ha₁b
  have hmnc : (a + a₁) / 2 ∉ critX W :=
    fun hmem => hnone_a _ hmem ⟨ham, hma₁⟩
  have hcm : ConsecFreeAt W e₁ e₂ ((a + a₁) / 2) := hinter _ ham hmb hmnc
  obtain ⟨h₁m, h₂m, h₁₂m, hltm, -, -⟩ := hcm
  have hle_a : edgeY e₁ a ≤ edgeY e₂ a :=
    edgeY_le_edgeY_left_of_slab ham hma₁ (vertex_outside_of_isSlab hslab_a)
      h₁m h₂m h₁₂m hltm
  obtain ⟨b₁, hslab_b, hab₁⟩ := exists_isSlab_left ha hb hab
  have hb₁b : b₁ < b := hslab_b.2.2.1
  have hnone_b : ∀ c ∈ critX W, ¬ (b₁ < c ∧ c < b) := hslab_b.2.2.2
  have hbn : b₁ < (b₁ + b) / 2 := by linarith
  have hnb : (b₁ + b) / 2 < b := by linarith
  have han : a < (b₁ + b) / 2 := lt_of_le_of_lt hab₁ hbn
  have hnnc : (b₁ + b) / 2 ∉ critX W :=
    fun hmem => hnone_b _ hmem ⟨hbn, hnb⟩
  have hcn : ConsecFreeAt W e₁ e₂ ((b₁ + b) / 2) := hinter _ han hnb hnnc
  obtain ⟨h₁n, h₂n, h₁₂n, hltn, -, -⟩ := hcn
  have hle_b : edgeY e₁ b ≤ edgeY e₂ b :=
    edgeY_le_edgeY_right_of_slab hbn hnb (vertex_outside_of_isSlab hslab_b)
      h₁n h₂n h₁₂n hltn
  have hstrict : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b :=
    edgeY_nondegenerate_of_between (ne_of_lt hab) hle_a hle_b hltm
  exact ⟨hle_a, hle_b, hstrict⟩

/-- A strip start at `a`: `a` is critical, some strip starts here, and no
consecutive-free witness merges in from a slab on the left. -/
def StartPair (W : Workspace) (e₁ e₂ : plane × plane) (a : ℝ) : Prop :=
  a ∈ critX W ∧ (∃ b, StripCond W e₁ e₂ a b) ∧
    ∀ a' : ℝ, IsSlab W a' a → ∀ x : ℝ, a' < x → x < a →
      ¬ (ConsecFreeAt W e₁ e₂ x ∧
        ∀ v ∈ W.allVertices,
          v 0 = a → v 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v 1)

/-- A maximal face strip: it starts at `a` and ends at the greatest right
endpoint satisfying the strip condition from `a`. -/
def IsFaceTrap (W : Workspace) (e₁ e₂ : plane × plane) (a b : ℝ) :
    Prop :=
  StartPair W e₁ e₂ a ∧ StripCond W e₁ e₂ a b ∧
    ∀ b'', StripCond W e₁ e₂ a b'' → b'' ≤ b

/-- A minimal left strip endpoint is a strip start: merging from the left
would extend the strip and contradict minimality. -/
theorem startPair_of_min {W : Workspace} {e₁ e₂ : plane × plane}
    {a b : ℝ} (h : StripCond W e₁ e₂ a b)
    (hmin : ∀ a'', StripCond W e₁ e₂ a'' b → a ≤ a'') :
    StartPair W e₁ e₂ a := by
  have ha : a ∈ critX W := h.1
  refine ⟨ha, ⟨b, h⟩, ?_⟩
  intro a' hslab x hx₁ hx₂ hmerge
  obtain ⟨hc, hcrit⟩ := hmerge
  have hmerged : StripCond W e₁ e₂ a' b :=
    stripCond_extend_left h hslab hx₁ hx₂ hc hcrit
  have hle : a ≤ a' := hmin a' hmerged
  have hlt : a' < a := hslab.2.2.1
  exact (not_le_of_gt hlt) hle

/-- The right endpoint of a maximal face strip is unique. -/
theorem isFaceTrap_unique_right {W : Workspace}
    {e₁ e₂ : plane × plane} {a b b' : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁ e₂ a b') :
    b = b' := by
  have hle : b' ≤ b := h.2.2 b' h'.2.1
  have hge : b ≤ b' := h'.2.2 b h.2.1
  exact le_antisymm hge hle

/-- Every strip start extends to a maximal face strip on the right. -/
theorem exists_isFaceTrap_of_startPair {W : Workspace}
    {e₁ e₂ : plane × plane} {a : ℝ}
    (h : StartPair W e₁ e₂ a) :
    ∃ b, IsFaceTrap W e₁ e₂ a b := by
  obtain ⟨b, hb, hmax⟩ := exists_max_stripCond_right h.2.1
  exact ⟨b, h, hb, hmax⟩

/-- A consecutive-free witness inside a slab lies in a maximal face strip
covering the slab: minimize the left end, then maximize the right end. -/
theorem consecFreeAt_exists_isFaceTrap {W : Workspace} {a b : ℝ}
    (hslab : IsSlab W a b) {e₁ e₂ : plane × plane} {x : ℝ}
    (hax : a < x) (hxb : x < b) (h : ConsecFreeAt W e₁ e₂ x) :
    ∃ a₀ b₀, IsFaceTrap W e₁ e₂ a₀ b₀ ∧ a₀ ≤ a ∧ b ≤ b₀ := by
  have hsc : StripCond W e₁ e₂ a b :=
    stripCond_of_isSlab hslab hax hxb h
  obtain ⟨a₀, ha₀sc, ha₀min⟩ := exists_min_stripCond_left ⟨a, hsc⟩
  have hstart : StartPair W e₁ e₂ a₀ := startPair_of_min ha₀sc ha₀min
  obtain ⟨b₀, hb₀sc, hb₀max⟩ := exists_max_stripCond_right ⟨b, ha₀sc⟩
  exact ⟨a₀, b₀, ⟨hstart, hb₀sc, hb₀max⟩, ha₀min a hsc, hb₀max b ha₀sc⟩

/-- A non-critical point strictly between two critical abscissas lies in a
slab: maximize the critical points below it and minimize those above. -/
theorem exists_isSlab_around {W : Workspace} {a b x : ℝ}
    (ha : a ∈ critX W) (hb : b ∈ critX W)
    (hax : a < x) (hxb : x < b) (hx : x ∉ critX W) :
    ∃ a' b', IsSlab W a' b' ∧ a ≤ a' ∧ a' < x ∧ x < b' ∧ b' ≤ b := by
  classical
  have hneL : ((critX W).toFinset.filter fun c => a ≤ c ∧ c ≤ x).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, le_rfl, le_of_lt hax⟩⟩
  obtain ⟨a', ha'S, hmax⟩ := Finset.exists_max_image _ id hneL
  have ha'mem : a' ∈ critX W :=
    List.mem_toFinset.mp (Finset.mem_filter.mp ha'S).1
  have haa' : a ≤ a' := (Finset.mem_filter.mp ha'S).2.1
  have ha'x : a' ≤ x := (Finset.mem_filter.mp ha'S).2.2
  have ha'xlt : a' < x :=
    lt_of_le_of_ne ha'x (by rintro rfl; exact hx ha'mem)
  have hneR : ((critX W).toFinset.filter fun c => x ≤ c ∧ c ≤ b).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, le_of_lt hxb, le_rfl⟩⟩
  obtain ⟨b', hb'S, hmin⟩ := Finset.exists_min_image _ id hneR
  have hb'mem : b' ∈ critX W :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hb'S).1
  have hxb' : x ≤ b' := (Finset.mem_filter.mp hb'S).2.1
  have hb'b : b' ≤ b := (Finset.mem_filter.mp hb'S).2.2
  have hxb'lt : x < b' :=
    lt_of_le_of_ne hxb' (by rintro rfl; exact hx hb'mem)
  refine ⟨a', b', ⟨ha'mem, hb'mem, lt_trans ha'xlt hxb'lt, ?_⟩, haa', ha'xlt,
    hxb'lt, hb'b⟩
  intro c hc hbet
  obtain ⟨hlt1, hlt2⟩ := hbet
  have hcne : c ≠ x := by rintro rfl; exact hx hc
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · have hcS : c ∈ (critX W).toFinset.filter fun c => a ≤ c ∧ c ≤ x :=
      Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hc, le_trans haa' (le_of_lt hlt1), le_of_lt hlt⟩
    have hle : c ≤ a' := hmax c hcS
    exact (not_le_of_gt hlt1) hle
  · have hcS : c ∈ (critX W).toFinset.filter fun c => x ≤ c ∧ c ≤ b :=
      Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hc, le_of_lt hgt, le_trans (le_of_lt hlt2) hb'b⟩
    have hle : b' ≤ c := hmin c hcS
    exact (not_le_of_gt hlt2) hle

/-- In general position, a strip cell over `[a, b]` lies in free space:
off the critical lines use the surrounding slab, and on an interior
critical line merge the two adjacent slabs at their midpoints. -/
theorem slabTrap_carrier_subset_of_stripCond {W : Workspace}
    (hGP : W.GeneralPosition) {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : StripCond W e₁ e₂ a b)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b} :
    (slabTrap a b e₁ e₂ h.2.2.1 h1 h2 hnd).carrier ⊆ W.freeSpace := by
  have ha : a ∈ critX W := h.1
  have hb : b ∈ critX W := h.2.1
  have hinter : ∀ x : ℝ, a < x → x < b → x ∉ critX W →
      ConsecFreeAt W e₁ e₂ x := h.2.2.2.1
  have hbound : ∀ c ∈ critX W, a < c → c < b → ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1 := h.2.2.2.2
  intro p hp
  rw [mem_slabTrap_carrier] at hp
  obtain ⟨hax, hxb, hplow, hpup⟩ := hp
  by_cases hxc : p 0 ∈ critX W
  · obtain ⟨d, hslabL, had⟩ := exists_isSlab_left ha hxc hax
    obtain ⟨e, hslabR, heb⟩ := exists_isSlab_right hxc hb hxb
    have hdc : d < p 0 := hslabL.2.2.1
    have hce : p 0 < e := hslabR.2.2.1
    have hnoneL : ∀ c ∈ critX W, ¬ (d < c ∧ c < p 0) := hslabL.2.2.2
    have hnoneR : ∀ c ∈ critX W, ¬ (p 0 < c ∧ c < e) := hslabR.2.2.2
    have hdx₀ : d < (d + p 0) / 2 := by linarith
    have hx₀c : (d + p 0) / 2 < p 0 := by linarith
    have hcx₁ : p 0 < (p 0 + e) / 2 := by linarith
    have hx₁e : (p 0 + e) / 2 < e := by linarith
    have hx₀nc : (d + p 0) / 2 ∉ critX W :=
      fun hmem => hnoneL _ hmem ⟨hdx₀, hx₀c⟩
    have hx₁nc : (p 0 + e) / 2 ∉ critX W :=
      fun hmem => hnoneR _ hmem ⟨hcx₁, hx₁e⟩
    have hc₀ : ConsecFreeAt W e₁ e₂ ((d + p 0) / 2) :=
      hinter _ (lt_of_le_of_lt had hdx₀) (lt_trans hx₀c hxb) hx₀nc
    have hc₁ : ConsecFreeAt W e₁ e₂ ((p 0 + e) / 2) :=
      hinter _ (lt_trans hax hcx₁) (lt_of_lt_of_le hx₁e heb) hx₁nc
    have hscM : StripCond W e₁ e₂ d e :=
      stripCond_extend_right (stripCond_of_isSlab hslabL hdx₀ hx₀c hc₀)
        hslabR hcx₁ hx₁e hc₁ (hbound (p 0) hxc hax hxb)
    obtain ⟨h₁, h₂, -, -, hconsec, y₀, hy₀mem, hy₀lo, hy₀hi⟩ := hc₀
    obtain ⟨h₁', h₂', -, -, hconsec', -⟩ := hc₁
    have hslabM : ∀ v ∈ W.allVertices, v 0 ≤ d ∨ v 0 = p 0 ∨ e ≤ v 0 :=
      vertex_outside_of_isSlab_pair hslabL hslabR
    obtain ⟨h1', h2', hnd'⟩ := stripCond_endpoint_orders hscM
    have hcar0 : (!₂[(d + p 0) / 2, y₀] : plane) ∈
        (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier :=
      mem_slabTrap_carrier_mk hdx₀ (lt_trans hx₀c hce) hy₀lo hy₀hi
    have hfree0 : (!₂[(d + p 0) / 2, y₀] : plane) ∈ W.freeSpace :=
      mem_slice.mp hy₀mem
    have hmem : ∃ q ∈ (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier,
        q ∈ W.freeSpace := ⟨_, hcar0, hfree0⟩
    have hsub : (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier ⊆
        W.freeSpace :=
      slabTrap_carrier_subset_of_merge hGP hdc hce hslabM
        hdx₀ hx₀c hcx₁ hx₁e h₁ h₂ h₁' h₂' hconsec hconsec'
        (hbound (p 0) hxc hax hxb) hmem
    apply hsub
    rw [mem_slabTrap_carrier]
    exact ⟨hdc, hce, hplow, hpup⟩
  · obtain ⟨a', b', hslab, -, hax', hxb', -⟩ :=
      exists_isSlab_around ha hb hax hxb hxc
    have hc : ConsecFreeAt W e₁ e₂ (p 0) := hinter _ hax hxb hxc
    have hsc : StripCond W e₁ e₂ a' b' :=
      stripCond_of_isSlab hslab hax' hxb' hc
    obtain ⟨h₁, h₂, -, -, hconsec, y₀, hy₀mem, hy₀lo, hy₀hi⟩ := hc
    obtain ⟨h1', h2', hnd'⟩ := stripCond_endpoint_orders hsc
    have hcar0 : (!₂[p 0, y₀] : plane) ∈
        (slabTrap a' b' e₁ e₂ hslab.2.2.1 h1' h2' hnd').carrier :=
      mem_slabTrap_carrier_mk hax' hxb' hy₀lo hy₀hi
    have hfree0 : (!₂[p 0, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀mem
    have hmem : ∃ q ∈ (slabTrap a' b' e₁ e₂ hslab.2.2.1 h1' h2' hnd').carrier,
        q ∈ W.freeSpace := ⟨_, hcar0, hfree0⟩
    have hsub : (slabTrap a' b' e₁ e₂ hslab.2.2.1 h1' h2' hnd').carrier ⊆
        W.freeSpace :=
      slabTrap_carrier_subset_of_slab hslab.2.2.1 (vertex_outside_of_isSlab hslab)
        hax' hxb' h₁ h₂ hconsec hmem
    apply hsub
    rw [mem_slabTrap_carrier]
    exact ⟨hax', hxb', hplow, hpup⟩

/-- A strip cell over `[a, b]` meets no vertex wall: a common point lies on
a wall vertex critical line, so merge the two adjacent slabs there. -/
theorem slabTrap_carrier_disjoint_wallSet_of_stripCond
    {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : StripCond W e₁ e₂ a b)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b} :
    ∀ s ∈ wallSet W, Disjoint
      (slabTrap a b e₁ e₂ h.2.2.1 h1 h2 hnd).carrier s.carrier := by
  have ha : a ∈ critX W := h.1
  have hb : b ∈ critX W := h.2.1
  have hinter : ∀ x : ℝ, a < x → x < b → x ∉ critX W →
      ConsecFreeAt W e₁ e₂ x := h.2.2.2.1
  have hbound : ∀ c ∈ critX W, a < c → c < b → ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1 := h.2.2.2.2
  intro s hs
  have hsmem : s ∈ wallSet W := hs
  simp only [wallSet, Set.mem_ofPred_eq] at hs
  obtain ⟨v, hvmem, hwall⟩ := hs
  have hsx : s.x = v 0 := by
    rcases hwall with hup | hdn
    · simp only [IsUpExt] at hup
      obtain ⟨hsx, -, -, -⟩ := hup
      exact hsx
    · simp only [IsDownExt] at hdn
      obtain ⟨hsx, -, -, -⟩ := hdn
      exact hsx
  rw [Set.disjoint_left]
  intro p hpT hps
  have hpsmem : p ∈ s.carrier := hps
  rw [mem_slabTrap_carrier] at hpT
  obtain ⟨hax, hxb, hplow, hpup⟩ := hpT
  simp only [VSeg.carrier, Set.mem_ofPred_eq] at hps
  obtain ⟨hp0, -, -⟩ := hps
  have hpv0 : p 0 = v 0 := hp0.trans hsx
  have hxc : p 0 ∈ critX W := mem_critX.mpr ⟨v, hvmem, hpv0.symm⟩
  obtain ⟨d, hslabL, had⟩ := exists_isSlab_left ha hxc hax
  obtain ⟨e, hslabR, heb⟩ := exists_isSlab_right hxc hb hxb
  have hdc : d < p 0 := hslabL.2.2.1
  have hce : p 0 < e := hslabR.2.2.1
  have hnoneL : ∀ c ∈ critX W, ¬ (d < c ∧ c < p 0) := hslabL.2.2.2
  have hnoneR : ∀ c ∈ critX W, ¬ (p 0 < c ∧ c < e) := hslabR.2.2.2
  have hdx₀ : d < (d + p 0) / 2 := by linarith
  have hx₀c : (d + p 0) / 2 < p 0 := by linarith
  have hcx₁ : p 0 < (p 0 + e) / 2 := by linarith
  have hx₁e : (p 0 + e) / 2 < e := by linarith
  have hx₀nc : (d + p 0) / 2 ∉ critX W :=
    fun hmem => hnoneL _ hmem ⟨hdx₀, hx₀c⟩
  have hx₁nc : (p 0 + e) / 2 ∉ critX W :=
    fun hmem => hnoneR _ hmem ⟨hcx₁, hx₁e⟩
  have hc₀ : ConsecFreeAt W e₁ e₂ ((d + p 0) / 2) :=
    hinter _ (lt_of_le_of_lt had hdx₀) (lt_trans hx₀c hxb) hx₀nc
  have hc₁ : ConsecFreeAt W e₁ e₂ ((p 0 + e) / 2) :=
    hinter _ (lt_trans hax hcx₁) (lt_of_lt_of_le hx₁e heb) hx₁nc
  have hscM : StripCond W e₁ e₂ d e :=
    stripCond_extend_right (stripCond_of_isSlab hslabL hdx₀ hx₀c hc₀)
      hslabR hcx₁ hx₁e hc₁ (hbound (p 0) hxc hax hxb)
  obtain ⟨h₁, h₂, -, -, -, -⟩ := hc₀
  obtain ⟨h₁', h₂', -, -, -, -⟩ := hc₁
  have hslabM : ∀ v ∈ W.allVertices, v 0 ≤ d ∨ v 0 = p 0 ∨ e ≤ v 0 :=
    vertex_outside_of_isSlab_pair hslabL hslabR
  obtain ⟨h1', h2', hnd'⟩ := stripCond_endpoint_orders hscM
  have hdisj : ∀ s ∈ wallSet W, Disjoint
      (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier
      s.carrier :=
    slabTrap_carrier_disjoint_wallSet_of_merge hdc hce hslabM
      hx₀c hcx₁ h₁ h₂ h₁' h₂' (hbound (p 0) hxc hax hxb)
  have hpcar : p ∈ (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier := by
    rw [mem_slabTrap_carrier]
    exact ⟨hdc, hce, hplow, hpup⟩
  exact Set.disjoint_left.mp (hdisj s hsmem) hpcar hpsmem

private theorem edges_of_isFaceTrap {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) : e₁ ∈ edges W ∧ e₂ ∈ edges W := by
  obtain ⟨-, hsc, -⟩ := h
  obtain ⟨ha, hb, hab, hinter, -⟩ := hsc
  obtain ⟨a₁, hslab, ha₁b⟩ := exists_isSlab_right ha hb hab
  have haa₁ : a < a₁ := hslab.2.2.1
  have hnone : ∀ c ∈ critX W, ¬ (a < c ∧ c < a₁) := hslab.2.2.2
  have ham : a < (a + a₁) / 2 := by linarith
  have hma₁ : (a + a₁) / 2 < a₁ := by linarith
  have hmb : (a + a₁) / 2 < b := lt_of_lt_of_le hma₁ ha₁b
  have hmnc : (a + a₁) / 2 ∉ critX W :=
    fun hmem => hnone _ hmem ⟨ham, hma₁⟩
  obtain ⟨hm₁, hm₂, -, -, -, -⟩ := hinter _ ham hmb hmnc
  exact ⟨(mem_crossingEdges.mp hm₁).1, (mem_crossingEdges.mp hm₂).1⟩

/-- Trapezoidal cell of a maximal face strip: the slab cell between the two
edges over `[a, b]`, with endpoint orders from the strip condition. -/
noncomputable def faceTrapOf (W : Workspace) (e₁ e₂ : plane × plane)
    (a b : ℝ) (h : IsFaceTrap W e₁ e₂ a b) : VTrap :=
  slabTrap a b e₁ e₂ h.2.1.2.2.1
    (stripCond_endpoint_orders h.2.1).1
    (stripCond_endpoint_orders h.2.1).2.1
    (stripCond_endpoint_orders h.2.1).2.2

/-- Edge and abscissa quadruples carrying maximal face strips: both edges
in `edges W`, both abscissas in `critX W`, satisfying `IsFaceTrap`. -/
noncomputable def faceQuadruples (W : Workspace) :
    Finset ((plane × plane) × (plane × plane) × ℝ × ℝ) :=
  open Classical in
    ((edges W).toFinset ×ˢ (edges W).toFinset ×ˢ
      (critX W).toFinset ×ˢ (critX W).toFinset).filter
      fun q => IsFaceTrap W q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Membership in `faceQuadruples` unfolds to the edge, abscissa and
`IsFaceTrap` conditions. -/
theorem mem_faceQuadruples {W : Workspace}
    {q : (plane × plane) × (plane × plane) × ℝ × ℝ} :
    q ∈ faceQuadruples W ↔
      q.1 ∈ edges W ∧ q.2.1 ∈ edges W ∧ q.2.2.1 ∈ critX W ∧
        q.2.2.2 ∈ critX W ∧ IsFaceTrap W q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp only [faceQuadruples, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, and_assoc]

/-- List of trapezoidal cells of all maximal face strips. -/
noncomputable def faceTrapList (W : Workspace) : List VTrap :=
  (faceQuadruples W).attach.toList.map fun q =>
    faceTrapOf W q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
      (mem_faceQuadruples.mp q.2).2.2.2.2

/-- Membership in a face cell unfolds to the slab bounds. -/
theorem mem_faceTrapOf_carrier {W : Workspace} {e₁ e₂ : plane × plane}
    {a b : ℝ} (h : IsFaceTrap W e₁ e₂ a b) {p : plane} :
    p ∈ (faceTrapOf W e₁ e₂ a b h).carrier ↔
      a < p 0 ∧ p 0 < b ∧ edgeY e₁ (p 0) < p 1 ∧ p 1 < edgeY e₂ (p 0) := by
  simp only [faceTrapOf, mem_slabTrap_carrier]

/-- Membership in `faceTrapList` unfolds to being a face cell of some
`IsFaceTrap` witness. -/
theorem mem_faceTrapList {W : Workspace} {T : VTrap} :
    T ∈ faceTrapList W ↔
      ∃ (e₁ e₂ : plane × plane) (a b : ℝ) (h : IsFaceTrap W e₁ e₂ a b),
        T = faceTrapOf W e₁ e₂ a b h := by
  simp only [faceTrapList, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2,
      (mem_faceQuadruples.mp q.2).2.2.2.2, rfl⟩
  · rintro ⟨e₁, e₂, a, b, h, rfl⟩
    obtain ⟨he₁, he₂⟩ := edges_of_isFaceTrap h
    have hmem : (e₁, e₂, a, b) ∈ faceQuadruples W :=
      mem_faceQuadruples.mpr ⟨he₁, he₂, h.2.1.1, h.2.1.2.1, h⟩
    exact ⟨⟨(e₁, e₂, a, b), hmem⟩, Finset.mem_attach _ _, rfl⟩

/-- Two consecutive-free edge pairs at a vertex-free abscissa `x` with a
common height strictly between each pair coincide. -/
theorem consecFreeAt_pair_unique {W : Workspace} {x y : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x)
    {e₁ e₂ e₁' e₂' : plane × plane}
    (h : ConsecFreeAt W e₁ e₂ x) (h' : ConsecFreeAt W e₁' e₂' x)
    (h1 : edgeY e₁ x < y) (h2 : y < edgeY e₂ x)
    (h1' : edgeY e₁' x < y) (h2' : y < edgeY e₂' x) :
    e₁ = e₁' ∧ e₂ = e₂' := by
  obtain ⟨hm₁, hm₂, -, -, hconsec, -⟩ := h
  obtain ⟨hm₁', hm₂', -, -, hconsec', -⟩ := h'
  have hlow : e₁ = e₁' := by
    rcases lt_trichotomy (edgeY e₁ x) (edgeY e₁' x) with hcmp | hcmp | hcmp
    · exact (hconsec e₁' hm₁' ⟨hcmp, lt_trans h1' h2⟩).elim
    · by_contra hne12
      exact edgeY_ne_of_mem_crossingEdges hv hm₁ hm₁' hne12 hcmp
    · exact (hconsec' e₁ hm₁ ⟨hcmp, lt_trans h1 h2'⟩).elim
  have hhigh : e₂ = e₂' := by
    rcases lt_trichotomy (edgeY e₂ x) (edgeY e₂' x) with hcmp | hcmp | hcmp
    · exact (hconsec' e₂ hm₂ ⟨lt_trans h1' h2, hcmp⟩).elim
    · by_contra hne12
      exact edgeY_ne_of_mem_crossingEdges hv hm₂ hm₂' hne12 hcmp
    · exact (hconsec e₂' hm₂' ⟨lt_trans h1 h2', hcmp⟩).elim
  exact ⟨hlow, hhigh⟩

/-- Two face cells sharing a carrier point arise from the same edge pair
and abscissa bounds. -/
theorem eq_of_mem_faceTrap_carriers {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    {e₁' e₂' : plane × plane} {a' b' : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁' e₂' a' b')
    {p : plane}
    (hp : p ∈ (faceTrapOf W e₁ e₂ a b h).carrier)
    (hp' : p ∈ (faceTrapOf W e₁' e₂' a' b' h').carrier) :
    e₁ = e₁' ∧ e₂ = e₂' ∧ a = a' ∧ b = b' := by
  rw [mem_faceTrapOf_carrier] at hp hp'
  obtain ⟨hax, hxb, hlo, hhi⟩ := hp
  obtain ⟨hax', hxb', hlo', hhi'⟩ := hp'
  obtain ⟨ha, hb, -, hinter, hbound⟩ := h.2.1
  obtain ⟨ha', hb', -, hinter', hbound'⟩ := h'.2.1
  have hpair : e₁ = e₁' ∧ e₂ = e₂' := by
    by_cases hxc : p 0 ∈ critX W
    · obtain ⟨a₁, hslab, ha₁b⟩ := exists_isSlab_right hxc hb hxb
      have hca₁ : p 0 < a₁ := hslab.2.2.1
      have hnone : ∀ c ∈ critX W, ¬ (p 0 < c ∧ c < a₁) := hslab.2.2.2
      have ha₁b' : a₁ ≤ b' :=
        le_of_not_gt fun hlt => hnone b' hb' ⟨hxb', hlt⟩
      have hcx₁ : p 0 < (p 0 + a₁) / 2 := by linarith
      have hx₁a₁ : (p 0 + a₁) / 2 < a₁ := by linarith
      have hx₁nc : (p 0 + a₁) / 2 ∉ critX W :=
        fun hmem => hnone _ hmem ⟨hcx₁, hx₁a₁⟩
      have hc₁ : ConsecFreeAt W e₁ e₂ ((p 0 + a₁) / 2) :=
        hinter _ (lt_trans hax hcx₁) (lt_of_lt_of_le hx₁a₁ ha₁b) hx₁nc
      have hc₁' : ConsecFreeAt W e₁' e₂' ((p 0 + a₁) / 2) :=
        hinter' _ (lt_trans hax' hcx₁) (lt_of_lt_of_le hx₁a₁ ha₁b') hx₁nc
      obtain ⟨hm₁, hm₂, -, hlt12, hconsec, -⟩ := hc₁
      obtain ⟨hm₁', hm₂', -, hlt12', hconsec', -⟩ := hc₁'
      have hv₁ : ∀ v ∈ W.allVertices, v 0 ≠ (p 0 + a₁) / 2 := by
        intro v hvmem heq
        exact hx₁nc (mem_critX.mpr ⟨v, hvmem, heq⟩)
      have hslab' : ∀ v ∈ W.allVertices, v 0 ≤ p 0 ∨ a₁ ≤ v 0 :=
        vertex_outside_of_isSlab hslab
      have hL_eq : edgeY e₁ ((p 0 + a₁) / 2)
          = edgeY e₁' ((p 0 + a₁) / 2) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases lt_trichotomy (edgeY e₂ ((p 0 + a₁) / 2))
              (edgeY e₁' ((p 0 + a₁) / 2)) with hcmp | hcmp | hcmp
          · have hne21 : e₂ ≠ e₁' := fun heq =>
                ne_of_lt hcmp
                  (congrArg (fun e => edgeY e ((p 0 + a₁) / 2)) heq)
            have hle : edgeY e₂ (p 0) ≤ edgeY e₁' (p 0) :=
              edgeY_le_edgeY_left_of_slab hcx₁ hx₁a₁ hslab' hm₂ hm₁'
                hne21 hcmp
            exact not_le_of_gt (lt_trans hlo' hhi) hle
          · have heq : e₂ = e₁' := by
              by_contra hne21
              exact edgeY_ne_of_mem_crossingEdges hv₁ hm₂ hm₁' hne21 hcmp
            rw [← heq] at hlo'
            exact lt_irrefl _ (lt_trans hlo' hhi)
          · exact hconsec _ hm₁' ⟨hlt, hcmp⟩
        · rcases lt_trichotomy (edgeY e₁ ((p 0 + a₁) / 2))
              (edgeY e₂' ((p 0 + a₁) / 2)) with hcmp | hcmp | hcmp
          · exact hconsec' _ hm₁ ⟨hgt, hcmp⟩
          · have heq : e₁ = e₂' := by
              by_contra hne12''
              exact edgeY_ne_of_mem_crossingEdges hv₁ hm₁ hm₂' hne12'' hcmp
            rw [heq] at hlo
            exact lt_irrefl _ (lt_trans hlo hhi')
          · have hne12'' : e₂' ≠ e₁ := fun heq =>
                ne_of_lt hcmp
                  (congrArg (fun e => edgeY e ((p 0 + a₁) / 2)) heq)
            have hle : edgeY e₂' (p 0) ≤ edgeY e₁ (p 0) :=
              edgeY_le_edgeY_left_of_slab hcx₁ hx₁a₁ hslab' hm₂' hm₁
                hne12'' hcmp
            exact not_le_of_gt (lt_trans hlo hhi') hle
      have he1 : e₁ = e₁' := by
        by_contra hne
        exact edgeY_ne_of_mem_crossingEdges hv₁ hm₁ hm₁' hne hL_eq
      have hU_eq : edgeY e₂ ((p 0 + a₁) / 2)
          = edgeY e₂' ((p 0 + a₁) / 2) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlow : edgeY e₁' ((p 0 + a₁) / 2)
              < edgeY e₂ ((p 0 + a₁) / 2) := by
            rw [← hL_eq]
            exact hlt12
          exact hconsec' _ hm₂ ⟨hlow, hlt⟩
        · have hlow : edgeY e₁ ((p 0 + a₁) / 2)
              < edgeY e₂' ((p 0 + a₁) / 2) := by
            rw [hL_eq]
            exact hlt12'
          exact hconsec _ hm₂' ⟨hlow, hgt⟩
      have he2 : e₂ = e₂' := by
        by_contra hne
        exact edgeY_ne_of_mem_crossingEdges hv₁ hm₂ hm₂' hne hU_eq
      exact ⟨he1, he2⟩
    · have hc : ConsecFreeAt W e₁ e₂ (p 0) := hinter _ hax hxb hxc
      have hc' : ConsecFreeAt W e₁' e₂' (p 0) := hinter' _ hax' hxb' hxc
      have hv : ∀ v ∈ W.allVertices, v 0 ≠ p 0 := by
        intro v hvmem heq
        exact hxc (mem_critX.mpr ⟨v, hvmem, heq⟩)
      exact consecFreeAt_pair_unique hv hc hc' hlo hhi hlo' hhi'
  obtain ⟨rfl, rfl⟩ := hpair
  have haa : a = a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha'b : a' < b := lt_trans hax' hxb
      obtain ⟨b₁, hslabL, hab₁⟩ := exists_isSlab_left ha ha' hlt
      have hb₁a' : b₁ < a' := hslabL.2.2.1
      have hnoneL : ∀ c ∈ critX W, ¬ (b₁ < c ∧ c < a') := hslabL.2.2.2
      have hmid1 : a < (b₁ + a') / 2 := by linarith
      have hmid2 : (b₁ + a') / 2 < b := by linarith
      have hmid_nc : (b₁ + a') / 2 ∉ critX W :=
        fun hmem => hnoneL _ hmem ⟨by linarith, by linarith⟩
      have hc_mid : ConsecFreeAt W e₁ e₂ ((b₁ + a') / 2) :=
        hinter _ hmid1 hmid2 hmid_nc
      have hcrit_a' : ∀ v ∈ W.allVertices, v 0 = a' →
          v 1 ≤ edgeY e₁ a' ∨ edgeY e₂ a' ≤ v 1 :=
        hbound a' ha' hlt ha'b
      obtain ⟨-, -, hno_merge⟩ := h'.1
      exact hno_merge b₁ hslabL _ (by linarith) (by linarith)
        ⟨hc_mid, hcrit_a'⟩
    · have hab' : a < b' := lt_trans hax hxb'
      obtain ⟨b₁, hslabL, hab₁⟩ := exists_isSlab_left ha' ha hgt
      have hb₁a : b₁ < a := hslabL.2.2.1
      have hnoneL : ∀ c ∈ critX W, ¬ (b₁ < c ∧ c < a) := hslabL.2.2.2
      have hmid1 : a' < (b₁ + a) / 2 := by linarith
      have hmid2 : (b₁ + a) / 2 < b' := by linarith
      have hmid_nc : (b₁ + a) / 2 ∉ critX W :=
        fun hmem => hnoneL _ hmem ⟨by linarith, by linarith⟩
      have hc_mid : ConsecFreeAt W e₁ e₂ ((b₁ + a) / 2) :=
        hinter' _ hmid1 hmid2 hmid_nc
      have hcrit_a : ∀ v ∈ W.allVertices, v 0 = a →
          v 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v 1 :=
        hbound' a ha hgt hab'
      obtain ⟨-, -, hno_merge⟩ := h.1
      exact hno_merge b₁ hslabL _ (by linarith) (by linarith)
        ⟨hc_mid, hcrit_a⟩
  subst haa
  have hbb : b = b' := isFaceTrap_unique_right h h'
  exact ⟨rfl, rfl, rfl, hbb⟩

/-- Distinct face parameters give disjoint face cells. -/
theorem faceTrapOf_carrier_disjoint {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    {e₁' e₂' : plane × plane} {a' b' : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁' e₂' a' b')
    (hne : (e₁, e₂, a, b) ≠ (e₁', e₂', a', b')) :
    Disjoint (faceTrapOf W e₁ e₂ a b h).carrier
      (faceTrapOf W e₁' e₂' a' b' h').carrier := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨he1, he2, ha, hb⟩ :=
    eq_of_mem_faceTrap_carriers h h' hp hp'
  apply hne
  rw [he1, he2, ha, hb]

/-- The list of face cells has no duplicates. -/
theorem faceTrapList_nodup {W : Workspace} :
    (faceTrapList W).Nodup := by
  unfold faceTrapList
  apply List.Nodup.map _ (Finset.nodup_toList _)
  intro a b hab
  obtain ⟨qa, hqa⟩ := a
  obtain ⟨qb, hqb⟩ := b
  dsimp only at hab
  obtain ⟨-, -, -, -, ha_trap⟩ := mem_faceQuadruples.mp hqa
  obtain ⟨-, -, -, -, hb_trap⟩ := mem_faceQuadruples.mp hqb
  obtain ⟨p, hp⟩ := VTrap.carrier_nonempty _
  have hcar : (faceTrapOf W qa.1 qa.2.1 qa.2.2.1 qa.2.2.2 ha_trap).carrier =
      (faceTrapOf W qb.1 qb.2.1 qb.2.2.1 qb.2.2.2 hb_trap).carrier :=
    congrArg VTrap.carrier hab
  have hp' : p ∈
      (faceTrapOf W qb.1 qb.2.1 qb.2.2.1 qb.2.2.2 hb_trap).carrier := by
    rw [← hcar]
    exact hp
  obtain ⟨he1, he2, ha_eq, hb_eq⟩ :=
    eq_of_mem_faceTrap_carriers ha_trap hb_trap hp hp'
  have hqq : qa = qb :=
    Prod.ext he1 (Prod.ext he2 (Prod.ext ha_eq hb_eq))
  exact Subtype.ext hqq

/-- Every listed face cell is disjoint from every vertex wall. -/
theorem faceTrapList_disjoint_wallSet {W : Workspace}
    {T : VTrap} (hT : T ∈ faceTrapList W) {s : VSeg}
    (hs : s ∈ wallSet W) : Disjoint T.carrier s.carrier := by
  rw [mem_faceTrapList] at hT
  obtain ⟨e₁, e₂, a, b, hface, rfl⟩ := hT
  exact slabTrap_carrier_disjoint_wallSet_of_stripCond hface.2.1 s hs

/-- A free-space point off critical lines sits strictly between two
crossing edges that are consecutive and free at its abscissa. -/
theorem consecFreeAt_of_mem_freeSpace {W : Workspace} {p : plane}
    (hp : p ∈ W.freeSpace) (hx : p 0 ∉ critX W) :
    ∃ e₁ e₂, ConsecFreeAt W e₁ e₂ (p 0) ∧
      edgeY e₁ (p 0) < p 1 ∧ p 1 < edgeY e₂ (p 0) := by
  have hv : ∀ v ∈ W.allVertices, v 0 ≠ p 0 := by
    intro v hvmem hcontra
    exact hx (mem_critX.mpr ⟨v, hvmem, hcontra⟩)
  have hmem_slice : p 1 ∈ slice W (p 0) := by
    rw [mem_slice]
    have hcoord := VerticalCells.mkPoint_eq_self p
    rw [← hcoord]
    exact hp
  obtain ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hmax, hmin⟩ :=
    exists_consecutive_crossing_around hv hmem_slice
  have hlt : edgeY e₁ (p 0) < edgeY e₂ (p 0) := lt_trans hlt₁ hlt₂
  have h₁₂ : e₁ ≠ e₂ := fun h =>
    ne_of_lt hlt (congrArg (fun e => edgeY e (p 0)) h)
  have hconsec : ∀ e ∈ crossingEdges W (p 0),
      ¬ (edgeY e₁ (p 0) < edgeY e (p 0) ∧
        edgeY e (p 0) < edgeY e₂ (p 0)) := by
    intro e he hbet
    obtain ⟨hlow, hup⟩ := hbet
    rcases lt_trichotomy (edgeY e (p 0)) (p 1) with hcmp | hcmp | hcmp
    · have hle := hmax e he hcmp
      exact not_le_of_gt hlow hle
    · have he_mem := mem_crossingEdges.mp he
      have hnv : e.1 0 ≠ e.2 0 := by
        rcases he_mem.2 with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · exact ne_of_lt (lt_trans hr1 hr2)
        · exact ne_of_gt (lt_trans hr1 hr2)
      have hclosed : e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
          e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0 := by
        rcases he_mem.2 with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · exact Or.inl ⟨le_of_lt hr1, le_of_lt hr2⟩
        · exact Or.inr ⟨le_of_lt hr1, le_of_lt hr2⟩
      have hseg : p ∈ segment ℝ e.1 e.2 := by
        rw [mem_segment_iff_edgeY hnv]
        exact ⟨hcmp.symm, hclosed⟩
      have hbound : p ∈ boundary W :=
        mem_boundary_iff_exists_edge.mpr ⟨e, he_mem.1, hseg⟩
      exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
        hbound hp
    · have hle := hmin e he hcmp
      exact not_le_of_gt hup hle
  exact ⟨e₁, e₂, ⟨he₁, he₂, h₁₂, hlt, hconsec,
    p 1, hmem_slice, hlt₁, hlt₂⟩, hlt₁, hlt₂⟩

/-- A free-space point off critical lines lies in the carrier of some listed
face cell. -/
theorem mem_faceTrapList_carrier_of_notMem_critX {W : Workspace}
    {p : plane} (hp : p ∈ W.freeSpace) (hx : p 0 ∉ critX W) :
    ∃ T ∈ faceTrapList W, p ∈ T.carrier := by
  obtain ⟨e₁, e₂, hconsec, hlt₁, hlt₂⟩ :=
    consecFreeAt_of_mem_freeSpace hp hx
  have he₁ : e₁ ∈ crossingEdges W (p 0) := hconsec.1
  obtain ⟨he₁mem, hcross⟩ := mem_crossingEdges.mp he₁
  have hverts := mem_allVertices_of_mem_edges he₁mem
  have h1crit : e₁.1 0 ∈ critX W := mem_critX.mpr ⟨e₁.1, hverts.1, rfl⟩
  have h2crit : e₁.2 0 ∈ critX W := mem_critX.mpr ⟨e₁.2, hverts.2, rfl⟩
  have hsurround :
      ∃ a b, a ∈ critX W ∧ b ∈ critX W ∧ a < p 0 ∧ p 0 < b := by
    rcases hcross with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact ⟨e₁.1 0, e₁.2 0, h1crit, h2crit, hlo, hhi⟩
    · exact ⟨e₁.2 0, e₁.1 0, h2crit, h1crit, hlo, hhi⟩
  obtain ⟨a, b, ha, hb, hax, hxb⟩ := hsurround
  obtain ⟨a', b', hslab, -, ha'x, hxb', -⟩ :=
    exists_isSlab_around ha hb hax hxb hx
  obtain ⟨a₀, b₀, hface, ha₀a, hbb₀⟩ :=
    consecFreeAt_exists_isFaceTrap hslab ha'x hxb' hconsec
  refine ⟨faceTrapOf W e₁ e₂ a₀ b₀ hface,
    mem_faceTrapList.mpr ⟨e₁, e₂, a₀, b₀, hface, rfl⟩, ?_⟩
  rw [mem_faceTrapOf_carrier hface]
  exact ⟨lt_of_le_of_lt ha₀a ha'x, lt_of_lt_of_le hxb' hbb₀, hlt₁, hlt₂⟩

/-- When no edge lies on the vertical line at `x`, every slice height
has a greatest frontier height strictly below it, and the open interval
between them lies in the slice. -/
theorem exists_max_frontier_lt {W : Workspace} {x y : ℝ}
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) (hy : y ∈ slice W x) :
    ∃ z ∈ frontier (slice W x), z < y ∧
      (∀ t ∈ frontier (slice W x), t < y → t ≤ z) ∧
      ∀ t, z < t → t < y → t ∈ slice W x := by
  classical
  obtain ⟨hlo, hlo_mem, hlo_lt⟩ := exists_frontier_lt_of_mem_slice hy
  obtain ⟨e₀, he₀, rfl, -⟩ := frontier_slice_subset W x hx hlo_mem
  have hSlow : ((edges W).toFinset.filter
      (fun e => edgeY e x ∈ frontier (slice W x) ∧ edgeY e x < y)).Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₀, hlo_mem, hlo_lt⟩⟩
  obtain ⟨e₁, he₁S, hmax⟩ :=
    Finset.exists_max_image _ (fun e => edgeY e x) hSlow
  have hz_mem : edgeY e₁ x ∈ frontier (slice W x) :=
    (Finset.mem_filter.mp he₁S).2.1
  have hlt₁ : edgeY e₁ x < y := (Finset.mem_filter.mp he₁S).2.2
  have hmax' : ∀ t ∈ frontier (slice W x), t < y → t ≤ edgeY e₁ x := by
    intro t ht_mem ht_lt
    obtain ⟨e, he, heq, -⟩ := frontier_slice_subset W x hx ht_mem
    have hmem_e : edgeY e x ∈ frontier (slice W x) := by
      rw [← heq]
      exact ht_mem
    have hlt_e : edgeY e x < y := by
      rw [← heq]
      exact ht_lt
    rw [heq]
    exact hmax e (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr he, hmem_e, hlt_e⟩)
  refine ⟨edgeY e₁ x, hz_mem, hlt₁, hmax', ?_⟩
  intro t hzt hty
  have ht_nfront : t ∉ frontier (slice W x) := by
    intro hmem
    have hle := hmax' t hmem hty
    linarith
  have hy_nfront : y ∉ frontier (slice W x) := fun hmem =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_slice W x))
      hmem hy
  have hbet : ∀ h ∈ frontier (slice W x),
      ¬ (t < h ∧ h < y) ∧ ¬ (y < h ∧ h < t) := by
    intro h hh
    constructor
    · rintro ⟨hlt1, hlt2⟩
      have hle := hmax' h hh hlt2
      linarith
    · rintro ⟨hlt1, hlt2⟩
      linarith
  have hiff := mem_slice_iff_of_no_frontier_between ht_nfront hy_nfront hbet
  exact hiff.mpr hy

/-- When no edge lies on the vertical line at `x`, every slice height
has a least frontier height strictly above it, and the open interval
between them lies in the slice. -/
theorem exists_min_frontier_gt {W : Workspace} {x y : ℝ}
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) (hy : y ∈ slice W x) :
    ∃ z ∈ frontier (slice W x), y < z ∧
      (∀ t ∈ frontier (slice W x), y < t → z ≤ t) ∧
      ∀ t, y < t → t < z → t ∈ slice W x := by
  classical
  obtain ⟨hhi, hhi_mem, hhi_gt⟩ := exists_frontier_gt_of_mem_slice hy
  obtain ⟨e₀, he₀, rfl, -⟩ := frontier_slice_subset W x hx hhi_mem
  have hShi : ((edges W).toFinset.filter
      (fun e => edgeY e x ∈ frontier (slice W x) ∧ y < edgeY e x)).Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₀, hhi_mem, hhi_gt⟩⟩
  obtain ⟨e₂, he₂S, hmin⟩ :=
    Finset.exists_min_image _ (fun e => edgeY e x) hShi
  have hz_mem : edgeY e₂ x ∈ frontier (slice W x) :=
    (Finset.mem_filter.mp he₂S).2.1
  have hgt₂ : y < edgeY e₂ x := (Finset.mem_filter.mp he₂S).2.2
  have hmin' : ∀ t ∈ frontier (slice W x), y < t → edgeY e₂ x ≤ t := by
    intro t ht_mem ht_gt
    obtain ⟨e, he, heq, -⟩ := frontier_slice_subset W x hx ht_mem
    have hmem_e : edgeY e x ∈ frontier (slice W x) := by
      rw [← heq]
      exact ht_mem
    have hgt_e : y < edgeY e x := by
      rw [← heq]
      exact ht_gt
    rw [heq]
    exact hmin e (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr he, hmem_e, hgt_e⟩)
  refine ⟨edgeY e₂ x, hz_mem, hgt₂, hmin', ?_⟩
  intro t hyt htz
  have ht_nfront : t ∉ frontier (slice W x) := by
    intro hmem
    have hle := hmin' t hmem hyt
    linarith
  have hy_nfront : y ∉ frontier (slice W x) := fun hmem =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_slice W x))
      hmem hy
  have hbet : ∀ h ∈ frontier (slice W x),
      ¬ (y < h ∧ h < t) ∧ ¬ (t < h ∧ h < y) := by
    intro h hh
    constructor
    · rintro ⟨hlt1, hlt2⟩
      have hle := hmin' h hh hlt1
      linarith
    · rintro ⟨hlt1, hlt2⟩
      linarith
  have hiff := mem_slice_iff_of_no_frontier_between hy_nfront ht_nfront hbet
  exact hiff.mp hy

/-- A height outside a slice but approximable from inside lies on the
slice frontier. -/
theorem mem_frontier_slice_of_notMem {W : Workspace} {c h : ℝ}
    (hh : h ∉ slice W c)
    (hseq : ∀ ε : ℝ, 0 < ε → ∃ s ∈ slice W c, |s - h| < ε) :
    h ∈ frontier (slice W c) := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs_mem, hs_lt⟩ := hseq ε hε
    refine ⟨s, hs_mem, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact hs_lt
  · exact subset_closure hh

/-- A frontier height off the vertex on a general-position critical line
lies on a strictly straddling edge. -/
theorem exists_straddle_of_mem_frontier {W : Workspace}
    (hGP : W.GeneralPosition) {c z : ℝ}
    (hz : z ∈ frontier (slice W c)) {v : plane}
    (hv : v ∈ W.allVertices) (hvc : v 0 = c) (hzne : z ≠ v 1) :
    ∃ e ∈ edges W, edgeY e c = z ∧
      (e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) := by
  have hx : ∀ e ∈ edges W, e.1 0 ≠ c ∨ e.2 0 ≠ c := by
    intro e he
    by_cases h1c : e.1 0 = c
    · exact Or.inr (fun h2c => edge_x_ne_of_gp hGP he (h1c.trans h2c.symm))
    · exact Or.inl h1c
  obtain ⟨e, he, hz_eq, hbounds⟩ := frontier_slice_subset W c hx hz
  have hverts := mem_allVertices_of_mem_edges he
  have hleft : e.1 0 ≠ c := by
    intro h1c
    have heq : e.1 = v :=
      eq_of_x_eq_of_gp hGP hverts.1 hv (h1c.trans hvc.symm)
    have hE : edgeY e c = v 1 := by
      rw [← hvc]
      exact edgeY_eq_snd_of_endpoint (edge_x_ne_of_gp hGP he) (Or.inl heq)
    have hzz : z = v 1 := by
      rw [hz_eq, hE]
    exact hzne hzz
  have hright : e.2 0 ≠ c := by
    intro h2c
    have heq : e.2 = v :=
      eq_of_x_eq_of_gp hGP hverts.2 hv (h2c.trans hvc.symm)
    have hE : edgeY e c = v 1 := by
      rw [← hvc]
      exact edgeY_eq_snd_of_endpoint (edge_x_ne_of_gp hGP he) (Or.inr heq)
    have hzz : z = v 1 := by
      rw [hz_eq, hE]
    exact hzne hzz
  refine ⟨e, he, hz_eq.symm, ?_⟩
  exact straddle_of_closed_range hbounds hleft hright

/-- A free-space point has a nearby free sample to the right preserving
all strict edge-height comparisons. -/
theorem exists_sample_right {W : Workspace} {p : plane}
    (hp : p ∈ W.freeSpace) {eR : ℝ} (hR : p 0 < eR) :
    ∃ x₁ : ℝ, p 0 < x₁ ∧ x₁ < eR ∧ (!₂[x₁, p 1] : plane) ∈ W.freeSpace ∧
      (∀ e ∈ edges W, edgeY e (p 0) < p 1 → edgeY e x₁ < p 1) ∧
      ∀ e ∈ edges W, p 1 < edgeY e (p 0) → p 1 < edgeY e x₁ := by
  classical
  have hcont : ∀ e : plane × plane,
      ContinuousAt (fun x : ℝ => edgeY e x) (p 0) := by
    intro e
    exact (continuous_edgeY e).continuousAt
  have hev : ∀ e ∈ (edges W).toFinset, ∀ᶠ x in nhds (p 0),
      (edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧
        (p 1 < edgeY e (p 0) → p 1 < edgeY e x) := by
    intro e _
    by_cases hlo : edgeY e (p 0) < p 1
    · filter_upwards
        [Filter.Tendsto.eventually_lt_const hlo (hcont e)] with x hx
      exact ⟨fun _ => hx, fun hcon => absurd hcon (not_lt_of_gt hlo)⟩
    · by_cases hhi : p 1 < edgeY e (p 0)
      · filter_upwards
          [Filter.Tendsto.eventually_const_lt hhi (hcont e)] with x hx
        exact ⟨fun hcon => absurd hcon hlo, fun _ => hx⟩
      · exact Filter.Eventually.of_forall fun x =>
          ⟨fun hcon => absurd hcon hlo, fun hcon => absurd hcon hhi⟩
  have hall : ∀ᶠ x in nhds (p 0), ∀ e ∈ (edges W).toFinset,
      (edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧
        (p 1 < edgeY e (p 0) → p 1 < edgeY e x) :=
    (Finset.eventually_all _).mpr hev
  rw [Metric.eventually_nhds_iff_ball] at hall
  obtain ⟨δe, hδe_pos, hball_e⟩ := hall
  obtain ⟨δo, hδo_pos, hball_o⟩ :=
    Metric.isOpen_iff.mp W.isOpen_freeSpace p hp
  have hRpos : 0 < eR - p 0 := sub_pos.mpr hR
  obtain ⟨δ, hδ_pos, hδ_le_e, hδ_le_o, hδ_le_R⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δe ∧ δ ≤ δo ∧ δ ≤ eR - p 0 :=
    ⟨min (min δe δo) (eR - p 0), lt_min (lt_min hδe_pos hδo_pos) hRpos,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _), min_le_right _ _⟩
  have habs : ∀ d : ℝ, |p 0 + d - p 0| = |d| := by
    intro d
    congr 1
    ring
  have hpos2 : (0 : ℝ) < δ / 2 := by linarith
  refine ⟨p 0 + δ / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · apply hball_o
    rw [Metric.mem_ball]
    have h := dist_mkPoint (p 0 + δ / 2) p
    have hneg : p 0 - (p 0 + δ / 2) = -(δ / 2) := by ring
    rw [hneg, abs_neg, abs_of_pos hpos2] at h
    rw [dist_comm, h]
    linarith
  · intro e he hlt
    have hmem : p 0 + δ / 2 ∈ Metric.ball (p 0) δe := by
      rw [Metric.mem_ball, Real.dist_eq, habs (δ / 2), abs_of_pos hpos2]
      linarith
    have hP := hball_e _ hmem e (List.mem_toFinset.mpr he)
    exact hP.1 hlt
  · intro e he hlt
    have hmem : p 0 + δ / 2 ∈ Metric.ball (p 0) δe := by
      rw [Metric.mem_ball, Real.dist_eq, habs (δ / 2), abs_of_pos hpos2]
      linarith
    have hP := hball_e _ hmem e (List.mem_toFinset.mpr he)
    exact hP.2 hlt

/-- A free-space point has a nearby free sample to the left preserving
all strict edge-height comparisons. -/
theorem exists_sample_left {W : Workspace} {p : plane}
    (hp : p ∈ W.freeSpace) {d : ℝ} (hd : d < p 0) :
    ∃ x₀ : ℝ, d < x₀ ∧ x₀ < p 0 ∧ (!₂[x₀, p 1] : plane) ∈ W.freeSpace ∧
      (∀ e ∈ edges W, edgeY e (p 0) < p 1 → edgeY e x₀ < p 1) ∧
      ∀ e ∈ edges W, p 1 < edgeY e (p 0) → p 1 < edgeY e x₀ := by
  classical
  have hcont : ∀ e : plane × plane,
      ContinuousAt (fun x : ℝ => edgeY e x) (p 0) := by
    intro e
    exact (continuous_edgeY e).continuousAt
  have hev : ∀ e ∈ (edges W).toFinset, ∀ᶠ x in nhds (p 0),
      (edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧
        (p 1 < edgeY e (p 0) → p 1 < edgeY e x) := by
    intro e _
    by_cases hlo : edgeY e (p 0) < p 1
    · filter_upwards
        [Filter.Tendsto.eventually_lt_const hlo (hcont e)] with x hx
      exact ⟨fun _ => hx, fun hcon => absurd hcon (not_lt_of_gt hlo)⟩
    · by_cases hhi : p 1 < edgeY e (p 0)
      · filter_upwards
          [Filter.Tendsto.eventually_const_lt hhi (hcont e)] with x hx
        exact ⟨fun hcon => absurd hcon hlo, fun _ => hx⟩
      · exact Filter.Eventually.of_forall fun x =>
          ⟨fun hcon => absurd hcon hlo, fun hcon => absurd hcon hhi⟩
  have hall : ∀ᶠ x in nhds (p 0), ∀ e ∈ (edges W).toFinset,
      (edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧
        (p 1 < edgeY e (p 0) → p 1 < edgeY e x) :=
    (Finset.eventually_all _).mpr hev
  rw [Metric.eventually_nhds_iff_ball] at hall
  obtain ⟨δe, hδe_pos, hball_e⟩ := hall
  obtain ⟨δo, hδo_pos, hball_o⟩ :=
    Metric.isOpen_iff.mp W.isOpen_freeSpace p hp
  have hdpos : 0 < p 0 - d := sub_pos.mpr hd
  obtain ⟨δ, hδ_pos, hδ_le_e, hδ_le_o, hδ_le_d⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δe ∧ δ ≤ δo ∧ δ ≤ p 0 - d :=
    ⟨min (min δe δo) (p 0 - d), lt_min (lt_min hδe_pos hδo_pos) hdpos,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _), min_le_right _ _⟩
  have habs : ∀ d : ℝ, |p 0 - d - p 0| = |d| := by
    intro d
    have hneg : p 0 - d - p 0 = -d := by ring
    rw [hneg, abs_neg]
  have hpos2 : (0 : ℝ) < δ / 2 := by linarith
  refine ⟨p 0 - δ / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · apply hball_o
    rw [Metric.mem_ball]
    have h := dist_mkPoint (p 0 - δ / 2) p
    have hpos : p 0 - (p 0 - δ / 2) = δ / 2 := by ring
    rw [hpos, abs_of_pos hpos2] at h
    rw [dist_comm, h]
    linarith
  · intro e he hlt
    have hmem : p 0 - δ / 2 ∈ Metric.ball (p 0) δe := by
      rw [Metric.mem_ball, Real.dist_eq, habs (δ / 2), abs_of_pos hpos2]
      linarith
    have hP := hball_e _ hmem e (List.mem_toFinset.mpr he)
    exact hP.1 hlt
  · intro e he hlt
    have hmem : p 0 - δ / 2 ∈ Metric.ball (p 0) δe := by
      rw [Metric.mem_ball, Real.dist_eq, habs (δ / 2), abs_of_pos hpos2]
      linarith
    have hP := hball_e _ hmem e (List.mem_toFinset.mpr he)
    exact hP.2 hlt

/-- A straddling edge at a slab's left end crosses at every interior
sample. -/
theorem mem_crossingEdges_of_straddle_right {W : Workspace} {c eR x₁ : ℝ}
    (hslab : IsSlab W c eR) (hc : c < x₁) (hxR : x₁ < eR)
    {e : plane × plane} (he : e ∈ edges W)
    (hstr : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) :
    e ∈ crossingEdges W x₁ := by
  rw [mem_crossingEdges]
  refine ⟨he, ?_⟩
  obtain ⟨-, -, -, hnone⟩ := hslab
  have hverts := mem_allVertices_of_mem_edges he
  rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2crit : e.2 0 ∈ critX W := mem_critX.mpr ⟨e.2, hverts.2, rfl⟩
    have he2 : eR ≤ e.2 0 := by
      by_contra hcon
      exact hnone _ h2crit ⟨h2, lt_of_not_ge hcon⟩
    exact Or.inl ⟨lt_trans h1 hc, lt_of_lt_of_le hxR he2⟩
  · have h1crit : e.1 0 ∈ critX W := mem_critX.mpr ⟨e.1, hverts.1, rfl⟩
    have he1 : eR ≤ e.1 0 := by
      by_contra hcon
      exact hnone _ h1crit ⟨h2, lt_of_not_ge hcon⟩
    exact Or.inr ⟨lt_trans h1 hc, lt_of_lt_of_le hxR he1⟩

/-- A straddling edge at a slab's right end crosses at every interior
sample. -/
theorem mem_crossingEdges_of_straddle_left {W : Workspace} {d c x₀ : ℝ}
    (hslab : IsSlab W d c) (hd : d < x₀) (hxc : x₀ < c)
    {e : plane × plane} (he : e ∈ edges W)
    (hstr : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) :
    e ∈ crossingEdges W x₀ := by
  rw [mem_crossingEdges]
  refine ⟨he, ?_⟩
  obtain ⟨-, -, -, hnone⟩ := hslab
  have hverts := mem_allVertices_of_mem_edges he
  rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1crit : e.1 0 ∈ critX W := mem_critX.mpr ⟨e.1, hverts.1, rfl⟩
    have he1 : e.1 0 ≤ d := by
      by_contra hcon
      exact hnone _ h1crit ⟨lt_of_not_ge hcon, h1⟩
    exact Or.inl ⟨lt_of_le_of_lt he1 hd, lt_trans hxc h2⟩
  · have h2crit : e.2 0 ∈ critX W := mem_critX.mpr ⟨e.2, hverts.2, rfl⟩
    have he2 : e.2 0 ≤ d := by
      by_contra hcon
      exact hnone _ h2crit ⟨lt_of_not_ge hcon, h1⟩
    exact Or.inr ⟨lt_of_le_of_lt he2 hd, lt_trans hxc h2⟩

/-- A crossing edge's closed x-range covers each slab endpoint. -/
theorem closed_range_of_mem_crossingEdges {W : Workspace} {a b x c : ℝ}
    (hslab : IsSlab W a b) (hax : a < x) (hxb : x < b)
    (hc : c = a ∨ c = b) {e : plane × plane}
    (he : e ∈ crossingEdges W x) :
    e.1 0 ≤ c ∧ c ≤ e.2 0 ∨ e.2 0 ≤ c ∧ c ≤ e.1 0 := by
  rw [mem_crossingEdges] at he
  obtain ⟨he_edges, hstr⟩ := he
  obtain ⟨-, -, -, hnone⟩ := hslab
  have hverts := mem_allVertices_of_mem_edges he_edges
  rcases hc with hca | hcb
  · rw [hca]
    rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1crit : e.1 0 ∈ critX W := mem_critX.mpr ⟨e.1, hverts.1, rfl⟩
      have he1 : e.1 0 ≤ a := by
        by_contra hcon
        exact hnone _ h1crit ⟨lt_of_not_ge hcon, lt_trans h1 hxb⟩
      exact Or.inl ⟨he1, le_of_lt (lt_trans hax h2)⟩
    · have h2crit : e.2 0 ∈ critX W := mem_critX.mpr ⟨e.2, hverts.2, rfl⟩
      have he2 : e.2 0 ≤ a := by
        by_contra hcon
        exact hnone _ h2crit ⟨lt_of_not_ge hcon, lt_trans h1 hxb⟩
      exact Or.inr ⟨he2, le_of_lt (lt_trans hax h2)⟩
  · rw [hcb]
    rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2crit : e.2 0 ∈ critX W := mem_critX.mpr ⟨e.2, hverts.2, rfl⟩
      have he2 : b ≤ e.2 0 := by
        by_contra hcon
        exact hnone _ h2crit ⟨lt_trans hax h2, lt_of_not_ge hcon⟩
      exact Or.inl ⟨le_of_lt (lt_trans h1 hxb), he2⟩
    · have h1crit : e.1 0 ∈ critX W := mem_critX.mpr ⟨e.1, hverts.1, rfl⟩
      have he1 : b ≤ e.1 0 := by
        by_contra hcon
        exact hnone _ h1crit ⟨lt_trans hax h2, lt_of_not_ge hcon⟩
      exact Or.inr ⟨le_of_lt (lt_trans h1 hxb), he1⟩

private theorem extremal_endpoint_contra {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hv : v ∈ W.allVertices)
    (hvc : v 0 = p 0) {z z' : ℝ} (hvside : v 1 < z ∨ z' < v 1)
    {e : plane × plane} (he : e ∈ edges W) (hnv : e.1 0 ≠ e.2 0)
    (hle : z ≤ edgeY e (p 0)) (hle' : edgeY e (p 0) ≤ z')
    (hend : e.1 0 = p 0 ∨ e.2 0 = p 0) :
    False := by
  have hE : edgeY e (p 0) = v 1 := by
    rw [← hvc]
    rcases hend with h1c | h2c
    · have hverts := mem_allVertices_of_mem_edges he
      have heq : e.1 = v :=
        eq_of_x_eq_of_gp hGP hverts.1 hv (h1c.trans hvc.symm)
      exact edgeY_eq_snd_of_endpoint hnv (Or.inl heq)
    · have hverts := mem_allVertices_of_mem_edges he
      have heq : e.2 = v :=
        eq_of_x_eq_of_gp hGP hverts.2 hv (h2c.trans hvc.symm)
      exact edgeY_eq_snd_of_endpoint hnv (Or.inr heq)
  rcases hvside with hvz | hvz'
  · rw [hE] at hle
    exact (not_le_of_gt hvz) hle
  · rw [hE] at hle'
    exact (not_le_of_gt hvz') hle'

private theorem extremal_edge_eq {W : Workspace} (hGP : W.GeneralPosition)
    {p v : plane} (hv : v ∈ W.allVertices) (hvc : v 0 = p 0)
    {w : ℝ} (hvw : v 1 ≠ w)
    {e e₀ : plane × plane} (he : e ∈ edges W) (he₀ : e₀ ∈ edges W)
    (hnv : e.1 0 ≠ e.2 0)
    (hclosed : e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
      e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0)
    (he_eq : edgeY e (p 0) = w) (h₀_eq : edgeY e₀ (p 0) = w)
    (hstr₀ : e₀.1 0 < p 0 ∧ p 0 < e₀.2 0 ∨
      e₀.2 0 < p 0 ∧ p 0 < e₀.1 0) :
    e = e₀ := by
  have hr0 : ((!₂[p 0, w] : plane)) 0 = p 0 := rfl
  have hr1 : ((!₂[p 0, w] : plane)) 1 = w := rfl
  have hnv₀ : e₀.1 0 ≠ e₀.2 0 := by
    rcases hstr₀ with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · exact ne_of_lt (lt_trans hs1 hs2)
    · exact ne_of_gt (lt_trans hs1 hs2)
  have hclosed₀ : e₀.1 0 ≤ p 0 ∧ p 0 ≤ e₀.2 0 ∨
      e₀.2 0 ≤ p 0 ∧ p 0 ≤ e₀.1 0 := by
    rcases hstr₀ with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · exact Or.inl ⟨le_of_lt hs1, le_of_lt hs2⟩
    · exact Or.inr ⟨le_of_lt hs1, le_of_lt hs2⟩
  have hseg_e : (!₂[p 0, w] : plane) ∈ segment ℝ e.1 e.2 := by
    rw [mem_segment_iff_edgeY hnv, hr0, hr1]
    exact ⟨he_eq.symm, hclosed⟩
  have hseg₀ : (!₂[p 0, w] : plane) ∈ segment ℝ e₀.1 e₀.2 := by
    rw [mem_segment_iff_edgeY hnv₀, hr0, hr1]
    exact ⟨h₀_eq.symm, hclosed₀⟩
  have hqnotv : (!₂[p 0, w] : plane) ∉ W.allVertices := by
    intro hmem
    have heqv : (!₂[p 0, w] : plane) = v :=
      eq_of_x_eq_of_gp hGP hmem hv (hr0.trans hvc.symm)
    have h1eq := congrArg (fun q : plane => q 1) heqv
    rw [hr1] at h1eq
    exact hvw h1eq.symm
  exact eq_of_mem_segment_of_notMem_allVertices he he₀ hseg_e hseg₀ hqnotv

private theorem consecFreeAt_extremal {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hv : v ∈ W.allVertices)
    (hvc : v 0 = p 0) (hp1 : p 1 ∈ slice W (p 0))
    {z z' : ℝ}
    (hzint : ∀ t, z < t → t < p 1 → t ∈ slice W (p 0))
    (hz'int : ∀ t, p 1 < t → t < z' → t ∈ slice W (p 0))
    {e₀ e₀' : plane × plane} (he₀ : e₀ ∈ edges W)
    (hz₀ : edgeY e₀ (p 0) = z)
    (hstr₀ : e₀.1 0 < p 0 ∧ p 0 < e₀.2 0 ∨ e₀.2 0 < p 0 ∧ p 0 < e₀.1 0)
    (he₀' : e₀' ∈ edges W) (hz₀' : edgeY e₀' (p 0) = z')
    (hstr₀' : e₀'.1 0 < p 0 ∧ p 0 < e₀'.2 0 ∨
      e₀'.2 0 < p 0 ∧ p 0 < e₀'.1 0)
    (hzp : z < p 1) (hz'p : p 1 < z') (hvside : v 1 < z ∨ z' < v 1)
    {a b x : ℝ} (hslab : IsSlab W a b) (hax : a < x) (hxb : x < b)
    (hc : p 0 = a ∨ p 0 = b) (hfree : p 1 ∈ slice W x)
    (hsign₀ : edgeY e₀ x < p 1) (hsign₀' : p 1 < edgeY e₀' x) :
    ConsecFreeAt W e₀ e₀' x := by
  have hcross_of_straddle : ∀ e : plane × plane, e ∈ edges W →
      (e.1 0 < p 0 ∧ p 0 < e.2 0 ∨ e.2 0 < p 0 ∧ p 0 < e.1 0) →
      e ∈ crossingEdges W x := by
    intro e he hstraddle
    rcases hc with hca | hcb
    · have hstr : e.1 0 < a ∧ a < e.2 0 ∨
        e.2 0 < a ∧ a < e.1 0 := by
        rw [← hca]
        exact hstraddle
      exact mem_crossingEdges_of_straddle_right hslab hax hxb he hstr
    · have hstr : e.1 0 < b ∧ b < e.2 0 ∨
        e.2 0 < b ∧ b < e.1 0 := by
        rw [← hcb]
        exact hstraddle
      exact mem_crossingEdges_of_straddle_left hslab hax hxb he hstr
  have hcross₀ : e₀ ∈ crossingEdges W x := hcross_of_straddle e₀ he₀ hstr₀
  have hcross₀' : e₀' ∈ crossingEdges W x :=
    hcross_of_straddle e₀' he₀' hstr₀'
  have hne : e₀ ≠ e₀' := by
    intro h
    have hcon := hsign₀'
    rw [← h] at hcon
    exact lt_irrefl _ (lt_trans hsign₀ hcon)
  have hlt : edgeY e₀ x < edgeY e₀' x := lt_trans hsign₀ hsign₀'
  refine ⟨hcross₀, hcross₀', hne, hlt, ?_, p 1, hfree, hsign₀, hsign₀'⟩
  intro e he hbet
  obtain ⟨hlow, hup⟩ := hbet
  have he_mem := mem_crossingEdges.mp he
  have hnv : e.1 0 ≠ e.2 0 := by
    rcases he_mem.2 with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · exact ne_of_lt (lt_trans hr1 hr2)
    · exact ne_of_gt (lt_trans hr1 hr2)
  have hclosed : e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
      e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0 := by
    rcases hc with hca | hcb
    · exact closed_range_of_mem_crossingEdges hslab hax hxb (Or.inl hca) he
    · exact closed_range_of_mem_crossingEdges hslab hax hxb (Or.inr hcb) he
  have hslab' : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0 :=
    vertex_outside_of_isSlab hslab
  have hne₀ : e₀ ≠ e := fun h =>
    ne_of_lt hlow (congrArg (fun e' => edgeY e' x) h)
  have hle_left : z ≤ edgeY e (p 0) := by
    rcases hc with hca | hcb
    · have hle := edgeY_le_edgeY_left_of_slab hax hxb hslab' hcross₀ he
        hne₀ hlow
      rw [← hca, hz₀] at hle
      exact hle
    · have hle := edgeY_le_edgeY_right_of_slab hax hxb hslab' hcross₀ he
        hne₀ hlow
      rw [← hcb, hz₀] at hle
      exact hle
  have hne' : e ≠ e₀' := fun h =>
    ne_of_lt hup (congrArg (fun e' => edgeY e' x) h)
  have hle_right : edgeY e (p 0) ≤ z' := by
    rcases hc with hca | hcb
    · have hle := edgeY_le_edgeY_left_of_slab hax hxb hslab' he hcross₀'
        hne' hup
      rw [← hca, hz₀'] at hle
      exact hle
    · have hle := edgeY_le_edgeY_right_of_slab hax hxb hslab' he hcross₀'
        hne' hup
      rw [← hcb, hz₀'] at hle
      exact hle
  have hzne : v 1 ≠ z := by
    rcases hvside with hvz | hvz'
    · exact ne_of_lt hvz
    · exact ne_of_gt (lt_trans hzp (lt_trans hz'p hvz'))
  have hz'ne : v 1 ≠ z' := by
    rcases hvside with hvz | hvz'
    · exact ne_of_lt (lt_trans hvz (lt_trans hzp hz'p))
    · exact ne_of_gt hvz'
  have hq0 : ((!₂[p 0, edgeY e (p 0)] : plane)) 0 = p 0 := rfl
  have hq1 : ((!₂[p 0, edgeY e (p 0)] : plane)) 1 = edgeY e (p 0) := rfl
  have hseg : (!₂[p 0, edgeY e (p 0)] : plane) ∈ segment ℝ e.1 e.2 := by
    rw [mem_segment_iff_edgeY hnv, hq0, hq1]
    exact ⟨rfl, hclosed⟩
  have hbound : (!₂[p 0, edgeY e (p 0)] : plane) ∈ boundary W :=
    mem_boundary_iff_exists_edge.mpr ⟨e, he_mem.1, hseg⟩
  have hnmem : edgeY e (p 0) ∉ slice W (p 0) := by
    intro hmem
    have hfree0 : (!₂[p 0, edgeY e (p 0)] : plane) ∈ W.freeSpace :=
      mem_slice.mp hmem
    exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hbound hfree0
  rcases lt_trichotomy (edgeY e (p 0)) (p 1) with hcmp | hcmp | hcmp
  · by_cases h1c : e.1 0 = p 0
    · exact extremal_endpoint_contra hGP hv hvc hvside he_mem.1 hnv hle_left
        hle_right (Or.inl h1c)
    · by_cases h2c : e.2 0 = p 0
      · exact extremal_endpoint_contra hGP hv hvc hvside he_mem.1 hnv
          hle_left hle_right (Or.inr h2c)
      · by_cases hzh : z < edgeY e (p 0)
        · exact hnmem (hzint _ hzh hcmp)
        · have heq_hz : edgeY e (p 0) = z :=
            le_antisymm (le_of_not_gt hzh) hle_left
          have hee₀ : e = e₀ := extremal_edge_eq hGP hv hvc hzne
            he_mem.1 he₀ hnv hclosed heq_hz hz₀ hstr₀
          rw [hee₀] at hlow
          exact lt_irrefl _ hlow
  · have hp0 : ((!₂[p 0, p 1] : plane)) 0 = p 0 := rfl
    have hp1' : ((!₂[p 0, p 1] : plane)) 1 = p 1 := rfl
    have hseg : (!₂[p 0, p 1] : plane) ∈ segment ℝ e.1 e.2 := by
      rw [mem_segment_iff_edgeY hnv, hp0, hp1']
      exact ⟨hcmp.symm, hclosed⟩
    have hbound : (!₂[p 0, p 1] : plane) ∈ boundary W :=
      mem_boundary_iff_exists_edge.mpr ⟨e, he_mem.1, hseg⟩
    have hfree0 : (!₂[p 0, p 1] : plane) ∈ W.freeSpace := mem_slice.mp hp1
    exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hbound hfree0
  · by_cases h1c : e.1 0 = p 0
    · exact extremal_endpoint_contra hGP hv hvc hvside he_mem.1 hnv hle_left
        hle_right (Or.inl h1c)
    · by_cases h2c : e.2 0 = p 0
      · exact extremal_endpoint_contra hGP hv hvc hvside he_mem.1 hnv
          hle_left hle_right (Or.inr h2c)
      · by_cases hhz' : edgeY e (p 0) < z'
        · exact hnmem (hz'int _ hcmp hhz')
        · have heq_hz' : edgeY e (p 0) = z' :=
            le_antisymm hle_right (le_of_not_gt hhz')
          have hee₀' : e = e₀' := extremal_edge_eq hGP hv hvc hz'ne
            he_mem.1 he₀' hnv hclosed heq_hz' hz₀' hstr₀'
          rw [hee₀'] at hup
          exact lt_irrefl _ hup

private theorem mem_faceTrapList_carrier_or_wallSet_of_side
    {W : Workspace} (hGP : W.GeneralPosition) {p v : plane}
    (hp : p ∈ W.freeSpace) (hv : v ∈ W.allVertices) (hvc : v 0 = p 0)
    (hlt : v 1 < p 1 ∨ p 1 < v 1) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  have hx : ∀ e ∈ edges W, e.1 0 ≠ p 0 ∨ e.2 0 ≠ p 0 := by
    intro e he
    by_cases h1 : e.1 0 = p 0
    · by_cases h2 : e.2 0 = p 0
      · exfalso
        exact edge_x_ne_of_gp hGP he (h1.trans h2.symm)
      · exact Or.inr h2
    · exact Or.inl h1
  have hp1mem : p 1 ∈ slice W (p 0) := by
    rw [mem_slice]
    have hcoord := VerticalCells.mkPoint_eq_self p
    rw [← hcoord]
    exact hp
  obtain ⟨z, hz_mem, hzp, hzmax, hzint⟩ :=
    exists_max_frontier_lt hx hp1mem
  obtain ⟨z', hz'_mem, hz'p, hz'min, hz'int⟩ :=
    exists_min_frontier_gt hx hp1mem
  by_cases hvside : v 1 < z ∨ z' < v 1
  · have hzne : z ≠ v 1 := by
      rcases hvside with hvz | hvz'
      · exact ne_of_gt hvz
      · exact ne_of_lt (lt_trans hzp (lt_trans hz'p hvz'))
    have hzne' : z' ≠ v 1 := by
      rcases hvside with hvz | hvz'
      · exact ne_of_gt (lt_trans hvz (lt_trans hzp hz'p))
      · exact ne_of_lt hvz'
    obtain ⟨e₀, he₀, hz₀, hstr₀⟩ :=
      exists_straddle_of_mem_frontier hGP hz_mem hv hvc hzne
    obtain ⟨e₀', he₀', hz₀', hstr₀'⟩ :=
      exists_straddle_of_mem_frontier hGP hz'_mem hv hvc hzne'
    have hverts₀ := mem_allVertices_of_mem_edges he₀
    have hp0crit : p 0 ∈ critX W := mem_critX.mpr ⟨v, hv, hvc⟩
    obtain ⟨eR, heRcrit, hp0R⟩ : ∃ eR, eR ∈ critX W ∧ p 0 < eR := by
      rcases hstr₀ with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact ⟨e₀.2 0, mem_critX.mpr ⟨e₀.2, hverts₀.2, rfl⟩, h2⟩
      · exact ⟨e₀.1 0, mem_critX.mpr ⟨e₀.1, hverts₀.1, rfl⟩, h2⟩
    obtain ⟨a₁, hslabR, -⟩ := exists_isSlab_right hp0crit heRcrit hp0R
    have hp0a₁ : p 0 < a₁ := hslabR.2.2.1
    obtain ⟨x₁, hp0x₁, hx₁a₁, hfree1, hsgn_lo, hsgn_hi⟩ :=
      exists_sample_right hp hp0a₁
    have hsign₀ : edgeY e₀ x₁ < p 1 :=
      hsgn_lo e₀ he₀ (by rw [hz₀]; exact hzp)
    have hsign₀' : p 1 < edgeY e₀' x₁ :=
      hsgn_hi e₀' he₀' (by rw [hz₀']; exact hz'p)
    have hfree1' : p 1 ∈ slice W x₁ := mem_slice.mpr hfree1
    have hconsecR : ConsecFreeAt W e₀ e₀' x₁ :=
      consecFreeAt_extremal hGP hv hvc hp1mem hzint
        hz'int he₀ hz₀ hstr₀ he₀' hz₀' hstr₀' hzp hz'p hvside hslabR hp0x₁
        hx₁a₁ (Or.inl rfl) hfree1' hsign₀ hsign₀'
    obtain ⟨a₀, b₀, hface, ha₀lo, hb₀hi⟩ :=
      consecFreeAt_exists_isFaceTrap hslabR hp0x₁ hx₁a₁ hconsecR
    by_cases ha₀eq : a₀ = p 0
    · exfalso
      subst ha₀eq
      obtain ⟨d, hdcrit, hdp0⟩ : ∃ d, d ∈ critX W ∧ d < p 0 := by
        rcases hstr₀ with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ⟨e₀.1 0, mem_critX.mpr ⟨e₀.1, hverts₀.1, rfl⟩, h1⟩
        · exact ⟨e₀.2 0, mem_critX.mpr ⟨e₀.2, hverts₀.2, rfl⟩, h1⟩
      obtain ⟨b₁, hslabL, -⟩ := exists_isSlab_left hdcrit hp0crit hdp0
      have hb₁p0 : b₁ < p 0 := hslabL.2.2.1
      obtain ⟨x₀, hb₁x₀, hx₀p0, hfree0, hsgn0_lo, hsgn0_hi⟩ :=
        exists_sample_left hp hb₁p0
      have hsign0 : edgeY e₀ x₀ < p 1 :=
        hsgn0_lo e₀ he₀ (by rw [hz₀]; exact hzp)
      have hsign0' : p 1 < edgeY e₀' x₀ :=
        hsgn0_hi e₀' he₀' (by rw [hz₀']; exact hz'p)
      have hfree0' : p 1 ∈ slice W x₀ := mem_slice.mpr hfree0
      have hconsecL : ConsecFreeAt W e₀ e₀' x₀ :=
        consecFreeAt_extremal hGP hv hvc hp1mem hzint
          hz'int he₀ hz₀ hstr₀ he₀' hz₀' hstr₀' hzp hz'p hvside hslabL
          hb₁x₀ hx₀p0 (Or.inr rfl) hfree0' hsign0 hsign0'
      have hcrit : ∀ v' ∈ W.allVertices, v' 0 = p 0 →
          v' 1 ≤ edgeY e₀ (p 0) ∨ edgeY e₀' (p 0) ≤ v' 1 := by
        intro v' hv' hv'0
        have heqv : v' = v :=
          eq_of_x_eq_of_gp hGP hv' hv (hv'0.trans hvc.symm)
        rcases hvside with hvz | hvz'
        · left
          rw [heqv, hz₀]
          exact le_of_lt hvz
        · right
          rw [heqv, hz₀']
          exact le_of_lt hvz'
      exact hface.1.2.2 b₁ hslabL x₀ hb₁x₀ hx₀p0 ⟨hconsecL, hcrit⟩
    · have ha₀lt : a₀ < p 0 := lt_of_le_of_ne ha₀lo ha₀eq
      have hb₀gt : p 0 < b₀ := lt_of_lt_of_le hp0a₁ hb₀hi
      have hlo : edgeY e₀ (p 0) < p 1 := by
        rw [hz₀]
        exact hzp
      have hhi : p 1 < edgeY e₀' (p 0) := by
        rw [hz₀']
        exact hz'p
      have hcar : p ∈ (faceTrapOf W e₀ e₀' a₀ b₀ hface).carrier := by
        rw [mem_faceTrapOf_carrier hface]
        exact ⟨ha₀lt, hb₀gt, hlo, hhi⟩
      exact Or.inl ⟨faceTrapOf W e₀ e₀' a₀ b₀ hface,
        mem_faceTrapList.mpr ⟨e₀, e₀', a₀, b₀, hface, rfl⟩, hcar⟩
  · have hzv : z ≤ v 1 := le_of_not_gt (fun h => hvside (Or.inl h))
    have hzv' : v 1 ≤ z' := le_of_not_gt (fun h => hvside (Or.inr h))
    rcases hlt with hlt_above | hlt_below
    · have hseg : ∀ t : ℝ, v 1 < t → t < p 1 →
          (!₂[v 0, t] : plane) ∈ W.freeSpace := by
        intro t hvt htp
        have hzt : z < t := lt_of_le_of_lt hzv hvt
        have hmem : t ∈ slice W (p 0) := hzint t hzt htp
        have hfree0 : (!₂[p 0, t] : plane) ∈ W.freeSpace := mem_slice.mp hmem
        rw [← hvc] at hfree0
        exact hfree0
      exact Or.inr
        (exists_mem_wallSet_carrier_of_above hv hvc.symm hlt_above hp hseg)
    · have hseg : ∀ t : ℝ, p 1 < t → t < v 1 →
          (!₂[v 0, t] : plane) ∈ W.freeSpace := by
        intro t htp htv
        have htz' : t < z' := lt_of_lt_of_le htv hzv'
        have hmem : t ∈ slice W (p 0) := hz'int t htp htz'
        have hfree0 : (!₂[p 0, t] : plane) ∈ W.freeSpace := mem_slice.mp hmem
        rw [← hvc] at hfree0
        exact hfree0
      exact Or.inr
        (exists_mem_wallSet_carrier_of_below hv hvc.symm hlt_below hp hseg)

/-- In general position, a free-space point strictly above a vertex on
its critical line lies in the carrier of some listed face cell or on
some vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet_of_above {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hp : p ∈ W.freeSpace)
    (hv : v ∈ W.allVertices) (hvc : v 0 = p 0) (hlt : v 1 < p 1) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  exact mem_faceTrapList_carrier_or_wallSet_of_side hGP hp hv hvc (Or.inl hlt)

/-- In general position, a free-space point strictly below a vertex on
its critical line lies in the carrier of some listed face cell or on
some vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet_of_below {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hp : p ∈ W.freeSpace)
    (hv : v ∈ W.allVertices) (hvc : v 0 = p 0) (hlt : p 1 < v 1) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  exact mem_faceTrapList_carrier_or_wallSet_of_side hGP hp hv hvc (Or.inr hlt)

/-- In general position, a free-space point on a critical line lies in
the carrier of some listed face cell or on some vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet_of_mem_critX {W : Workspace}
    (hGP : W.GeneralPosition) {p : plane} (hp : p ∈ W.freeSpace)
    (hc : p 0 ∈ critX W) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  obtain ⟨v, hv, hvc⟩ := mem_critX.mp hc
  have hne : p 1 ≠ v 1 := by
    intro heq
    have hpcoord := VerticalCells.mkPoint_eq_self p
    have hvcoord := VerticalCells.mkPoint_eq_self v
    rw [heq, ← hvc] at hpcoord
    have hpv : p = v := hpcoord.trans hvcoord.symm
    have hbound : p ∈ boundary W := by
      rw [hpv]
      exact mem_boundary_of_mem_allVertices hv
    exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hbound hp
  rcases lt_trichotomy (p 1) (v 1) with hlt | heq | hgt
  · exact mem_faceTrapList_carrier_or_wallSet_of_below hGP hp hv hvc hlt
  · exact absurd heq hne
  · exact mem_faceTrapList_carrier_or_wallSet_of_above hGP hp hv hvc hgt

/-- In general position, every free-space point lies in a listed face
cell or on a vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet {W : Workspace}
    (hGP : W.GeneralPosition) {p : plane} (hp : p ∈ W.freeSpace) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  by_cases hc : p 0 ∈ critX W
  · exact mem_faceTrapList_carrier_or_wallSet_of_mem_critX hGP hp hc
  · exact Or.inl (mem_faceTrapList_carrier_of_notMem_critX hp hc)

/-- In general position, a face cell lies in free space. -/
theorem faceTrapOf_carrier_subset {W : Workspace}
    (hGP : W.GeneralPosition) {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) :
    (faceTrapOf W e₁ e₂ a b h).carrier ⊆ W.freeSpace := by
  simp only [faceTrapOf]
  exact slabTrap_carrier_subset_of_stripCond hGP h.2.1

/-- The vertical decomposition of a general-position workspace: the
listed face cells together with the vertex walls. -/
noncomputable def verticalTrapDecomp (W : Workspace)
    (hGP : W.GeneralPosition) : TrapDecomp W.freeSpace where
  m := (faceTrapList W).length
  k := (wallList W).length
  trap := fun i => (faceTrapList W).get i
  wall := fun j => (wallList W).get j
  pairwise_disjoint := by
    intro a b hne
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change Disjoint ((faceTrapList W).get i).carrier
          ((faceTrapList W).get j).carrier
        have hij : i ≠ j := by
          rintro rfl
          exact hne rfl
        have hi := List.get_mem (faceTrapList W) i
        have hj := List.get_mem (faceTrapList W) j
        rw [mem_faceTrapList] at hi hj
        obtain ⟨e₁, e₂, a, b, h, heq₁⟩ := hi
        obtain ⟨e₁', e₂', a', b', h', heq₂⟩ := hj
        rw [heq₁, heq₂]
        refine faceTrapOf_carrier_disjoint h h' ?_
        rintro heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        have hcell : (faceTrapList W).get i = (faceTrapList W).get j := by
          rw [heq₁, heq₂]
        have hinj := (List.Nodup.get_inj_iff faceTrapList_nodup).mp hcell
        exact hij hinj
      | inr j =>
        change Disjoint ((faceTrapList W).get i).carrier
          ((wallList W).get j).carrier
        have hi : (faceTrapList W).get i ∈ faceTrapList W :=
          List.get_mem (faceTrapList W) i
        have hs : (wallList W).get j ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) j)
        exact faceTrapList_disjoint_wallSet hi hs
    | inr i =>
      cases b with
      | inl j =>
        change Disjoint ((wallList W).get i).carrier
          ((faceTrapList W).get j).carrier
        have hi : (faceTrapList W).get j ∈ faceTrapList W :=
          List.get_mem (faceTrapList W) j
        have hs : (wallList W).get i ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) i)
        exact (faceTrapList_disjoint_wallSet hi hs).symm
      | inr j =>
        change Disjoint ((wallList W).get i).carrier
          ((wallList W).get j).carrier
        have hij : i ≠ j := by
          rintro rfl
          exact hne rfl
        have hi : (wallList W).get i ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) i)
        have hj : (wallList W).get j ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) j)
        have hst : (wallList W).get i ≠ (wallList W).get j := by
          rintro heq
          exact hij ((List.Nodup.get_inj_iff (wallList_nodup hGP)).mp heq)
        exact wallSet_disjoint hi hj hst
  iUnion_eq := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      rw [Set.mem_union] at hp
      rcases hp with hp | hp
      · rw [Set.mem_iUnion] at hp
        obtain ⟨i, hpi⟩ := hp
        have hsub : ((faceTrapList W).get i).carrier ⊆ W.freeSpace := by
          have hi := List.get_mem (faceTrapList W) i
          rw [mem_faceTrapList] at hi
          obtain ⟨e₁, e₂, a, b, h, heq⟩ := hi
          rw [heq]
          exact faceTrapOf_carrier_subset hGP h
        exact hsub hpi
      · rw [Set.mem_iUnion] at hp
        obtain ⟨j, hpj⟩ := hp
        have hsub : ((wallList W).get j).carrier ⊆ W.freeSpace :=
          wallSet_carrier_subset (mem_wallList_iff.mp
            (List.get_mem (wallList W) j))
        exact hsub hpj
    · intro hp
      rcases mem_faceTrapList_carrier_or_wallSet hGP hp with
        ⟨T, hTmem, hpT⟩ | ⟨s, hs, hps⟩
      · obtain ⟨n, hn⟩ := List.mem_iff_get.mp hTmem
        rw [← hn] at hpT
        simp only [Set.mem_union, Set.mem_iUnion]
        exact Or.inl ⟨n, hpT⟩
      · have hsL : s ∈ wallList W := mem_wallList_iff.mpr hs
        obtain ⟨n, hn⟩ := List.mem_iff_get.mp hsL
        rw [← hn] at hps
        simp only [Set.mem_union, Set.mem_iUnion]
        exact Or.inr ⟨n, hps⟩

/-- Critical abscissas are bounded by the vertex count. -/
theorem length_critX_le (W : Workspace) :
    (critX W).length ≤ W.vertexCount := by
  classical
  rw [← length_allVertices]
  simp only [critX, List.length_insertionSort]
  calc ((W.allVertices.map fun v => v 0).dedup).length
        ≤ (W.allVertices.map fun v => v 0).length :=
          List.Sublist.length_le (List.dedup_sublist _)
      _ = W.allVertices.length := List.length_map _

/-- Each critical abscissa comes from a unique vertex in general position. -/
theorem existsUnique_vertex_of_mem_critX {W : Workspace}
    (hGP : W.GeneralPosition) {a : ℝ} (ha : a ∈ critX W) :
    ∃! v, v ∈ W.allVertices ∧ v 0 = a := by
  obtain ⟨v, hv, hxa⟩ := mem_critX.mp ha
  refine ⟨v, ⟨hv, hxa⟩, ?_⟩
  intro w hw
  obtain ⟨hwmem, hxw⟩ := hw
  exact eq_of_x_eq_of_gp hGP hwmem hv (hxw.trans hxa.symm)

/-- The face cell list has one entry per face quadruple. -/
theorem length_faceTrapList (W : Workspace) :
    (faceTrapList W).length = (faceQuadruples W).card := by
  simp only [faceTrapList, List.length_map, Finset.length_toList,
    Finset.card_attach]

/-- Distinct edges whose closed ranges cover `a`, with weak height
order both ways at `a` (so equal heights there), give a contradiction
when the first edge has no endpoint on the line at `a`: the common
point at `a` lies on both closed segments, and is either a vertex
(forcing an endpoint of the first edge) or a non-vertex (forcing the
edges to coincide). -/
private theorem order_flip_contra {W : Workspace} (hGP : W.GeneralPosition)
    {a : ℝ}
    {f g : plane × plane} (hf : f ∈ edges W) (hg : g ∈ edges W)
    (hfg : f ≠ g)
    (hnf1 : f.1 0 ≠ a) (hnf2 : f.2 0 ≠ a)
    (hclosedf : f.1 0 ≤ a ∧ a ≤ f.2 0 ∨ f.2 0 ≤ a ∧ a ≤ f.1 0)
    (hclosedg : g.1 0 ≤ a ∧ a ≤ g.2 0 ∨ g.2 0 ≤ a ∧ a ≤ g.1 0)
    (hle1 : edgeY f a ≤ edgeY g a) (hle2 : edgeY g a ≤ edgeY f a) :
    False := by
  have heq : edgeY f a = edgeY g a := le_antisymm hle1 hle2
  have hnvf : f.1 0 ≠ f.2 0 := edge_x_ne_of_gp hGP hf
  have hnvg : g.1 0 ≠ g.2 0 := edge_x_ne_of_gp hGP hg
  have hq0 : ((!₂[a, edgeY f a] : plane)) 0 = a := rfl
  have hq1 : ((!₂[a, edgeY f a] : plane)) 1 = edgeY f a := rfl
  have hsegf : (!₂[a, edgeY f a] : plane) ∈ segment ℝ f.1 f.2 := by
    rw [mem_segment_iff_edgeY hnvf, hq0, hq1]
    exact ⟨rfl, hclosedf⟩
  have hsegg : (!₂[a, edgeY f a] : plane) ∈ segment ℝ g.1 g.2 := by
    rw [mem_segment_iff_edgeY hnvg, hq0, hq1]
    exact ⟨heq, hclosedg⟩
  by_cases hqmem : (!₂[a, edgeY f a] : plane) ∈ W.allVertices
  · rcases vertex_mem_segment_eq_endpoint hf hqmem hsegf with h | h
    · have hfa : f.1 0 = a := by
        rw [← h]
        exact hq0
      exact (hnf1 hfa).elim
    · have hfa : f.2 0 = a := by
        rw [← h]
        exact hq0
      exact (hnf2 hfa).elim
  · exact (hfg (eq_of_mem_segment_of_notMem_allVertices hf hg
      hsegf hsegg hqmem)).elim

/-- Strict edge order transfers from the left sample to the right
sample across the middle line `a`, for distinct edges crossing both
samples: a flip would force weak orders both ways at `a`, ruled out
above. -/
private theorem order_transfer_right {W : Workspace}
    (hGP : W.GeneralPosition) {a' a a₁ x₀ x₁ : ℝ}
    (hslabL : ∀ v ∈ W.allVertices, v 0 ≤ a' ∨ a ≤ v 0)
    (hslabR : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ a₁ ≤ v 0)
    (ha'₀ : a' < x₀) (hx₀a : x₀ < a) (hax₁ : a < x₁) (hx₁a₁ : x₁ < a₁)
    {f g : plane × plane}
    (hf₀ : f ∈ crossingEdges W x₀) (hg₀ : g ∈ crossingEdges W x₀)
    (hf₁ : f ∈ crossingEdges W x₁) (hg₁ : g ∈ crossingEdges W x₁)
    (hfg : f ≠ g)
    (hlt : edgeY f x₀ < edgeY g x₀) : edgeY f x₁ < edgeY g x₁ := by
  have hle1 : edgeY f a ≤ edgeY g a :=
    edgeY_le_edgeY_right_of_slab ha'₀ hx₀a hslabL hf₀ hg₀ hfg hlt
  have hvx₁ : ∀ v ∈ W.allVertices, v 0 ≠ x₁ :=
    fun v hvmem => vertex_x_ne_of_slab hax₁ hx₁a₁ hslabR hvmem
  have hne_x₁ : edgeY f x₁ ≠ edgeY g x₁ :=
    edgeY_ne_of_mem_crossingEdges hvx₁ hf₁ hg₁ hfg
  rcases lt_trichotomy (edgeY f x₁) (edgeY g x₁) with hcmp | hcmp | hcmp
  · exact hcmp
  · exact (hne_x₁ hcmp).elim
  · have hle2 : edgeY g a ≤ edgeY f a :=
      edgeY_le_edgeY_left_of_slab hax₁ hx₁a₁ hslabR hg₁ hf₁ hfg.symm hcmp
    have hstrf := straddle_c_of_mem_crossingEdges_both hx₀a hax₁ hf₀ hf₁
    have hstrg := straddle_c_of_mem_crossingEdges_both hx₀a hax₁ hg₀ hg₁
    have hclosedf : f.1 0 ≤ a ∧ a ≤ f.2 0 ∨ f.2 0 ≤ a ∧ a ≤ f.1 0 :=
      Or.imp (fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩)
        (fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩) hstrf
    have hclosedg : g.1 0 ≤ a ∧ a ≤ g.2 0 ∨ g.2 0 ≤ a ∧ a ≤ g.1 0 :=
      Or.imp (fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩)
        (fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩) hstrg
    have hnf1 : f.1 0 ≠ a := by
      rcases hstrf with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ne_of_lt h1
      · exact ne_of_gt h2
    have hnf2 : f.2 0 ≠ a := by
      rcases hstrf with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact ne_of_gt h2
      · exact ne_of_lt h1
    exact (order_flip_contra hGP (mem_crossingEdges.mp hf₁).1
      (mem_crossingEdges.mp hg₁).1 hfg hnf1 hnf2 hclosedf
      hclosedg hle1 hle2).elim

/-- An edge crossing a sample strictly inside `(a', a₁)`, where
`[a', a]` and `[a, a₁]` are slabs, with no endpoint on the middle
line `a` strictly straddles `a`. -/
private theorem straddle_of_crossing_of_no_endpoint {W : Workspace}
    {a' a a₁ s : ℝ} (hslabL : IsSlab W a' a) (hslabR : IsSlab W a a₁)
    (hs1 : a' < s) (hs2 : s < a₁) {e : plane × plane}
    (he : e ∈ crossingEdges W s) (hne1 : e.1 0 ≠ a)
    (hne2 : e.2 0 ≠ a) :
    e.1 0 < a ∧ a < e.2 0 ∨ e.2 0 < a ∧ a < e.1 0 := by
  rcases lt_trichotomy s a with hlt | heq | hgt
  · have hclosed := closed_range_of_mem_crossingEdges hslabL hs1 hlt
      (Or.inr rfl) he
    exact straddle_of_closed_range hclosed hne1 hne2
  · subst heq
    exact (mem_crossingEdges.mp he).2
  · have hclosed := closed_range_of_mem_crossingEdges hslabR hgt hs2
      (Or.inl rfl) he
    exact straddle_of_closed_range hclosed hne1 hne2

/-- In general position, at a strip start with a slab ending at `a`,
a vertex on the critical line either lies strictly between the two
strip edges there or coincides with one of their endpoints. -/
theorem startPair_straddle_or_incident {W : Workspace}
    (hGP : W.GeneralPosition) {e₁ e₂ : plane × plane} {a' a : ℝ}
    {v : plane} (h : StartPair W e₁ e₂ a) (hslab : IsSlab W a' a)
    (hv : v ∈ W.allVertices) (hvx : v 0 = a) :
    (edgeY e₁ a < v 1 ∧ v 1 < edgeY e₂ a) ∨
      v = e₁.1 ∨ v = e₁.2 ∨ v = e₂.1 ∨ v = e₂.2 := by
  obtain ⟨ha, hstrip_ex, hnomerge⟩ := h
  obtain ⟨b, hstrip⟩ := hstrip_ex
  have hb : b ∈ critX W := hstrip.2.1
  have hab : a < b := hstrip.2.2.1
  obtain ⟨a₁, hslabR, ha₁b⟩ := exists_isSlab_right ha hb hab
  have ha'a : a' < a := hslab.2.2.1
  have haa₁ : a < a₁ := hslabR.2.2.1
  have hnoneR : ∀ c ∈ critX W, ¬ (a < c ∧ c < a₁) := hslabR.2.2.2
  have ha'₀ : a' < (a' + a) / 2 := by linarith
  have hx₀a : (a' + a) / 2 < a := by linarith
  have hax₁ : a < (a + a₁) / 2 := by linarith
  have hx₁a₁ : (a + a₁) / 2 < a₁ := by linarith
  have hx₁b : (a + a₁) / 2 < b := lt_of_lt_of_le hx₁a₁ ha₁b
  have hx₁nc : (a + a₁) / 2 ∉ critX W :=
    fun hmem => hnoneR _ hmem ⟨hax₁, hx₁a₁⟩
  have hcR : ConsecFreeAt W e₁ e₂ ((a + a₁) / 2) :=
    hstrip.2.2.2.1 _ hax₁ hx₁b hx₁nc
  obtain ⟨he₁₁, he₂₁, h₁₂, hltR, hconsecR, yR, hyRmem, hyRlo, hyRhi⟩ := hcR
  have hslabL' : ∀ v ∈ W.allVertices, v 0 ≤ a' ∨ a ≤ v 0 :=
    vertex_outside_of_isSlab hslab
  have hslabR' : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ a₁ ≤ v 0 :=
    vertex_outside_of_isSlab hslabR
  have he₁_edges : e₁ ∈ edges W := (mem_crossingEdges.mp he₁₁).1
  have he₂_edges : e₂ ∈ edges W := (mem_crossingEdges.mp he₂₁).1
  have hverts₁ := mem_allVertices_of_mem_edges he₁_edges
  have hverts₂ := mem_allVertices_of_mem_edges he₂_edges
  by_contra hcon
  have hstrad : ¬ (edgeY e₁ a < v 1 ∧ v 1 < edgeY e₂ a) :=
    fun hh => hcon (Or.inl hh)
  have hne1 : v ≠ e₁.1 := fun hh => hcon (Or.inr (Or.inl hh))
  have hne2 : v ≠ e₁.2 := fun hh => hcon (Or.inr (Or.inr (Or.inl hh)))
  have hne3 : v ≠ e₂.1 :=
    fun hh => hcon (Or.inr (Or.inr (Or.inr (Or.inl hh))))
  have hne4 : v ≠ e₂.2 :=
    fun hh => hcon (Or.inr (Or.inr (Or.inr (Or.inr hh))))
  have hcrit : ∀ v' ∈ W.allVertices, v' 0 = a →
      v' 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v' 1 := by
    intro v' hv' hx'
    have heq : v' = v := eq_of_x_eq_of_gp hGP hv' hv (hx'.trans hvx.symm)
    rw [heq]
    by_cases h1 : edgeY e₁ a < v 1
    · by_cases h2 : v 1 < edgeY e₂ a
      · exact (hstrad ⟨h1, h2⟩).elim
      · exact Or.inr (le_of_not_gt h2)
    · exact Or.inl (le_of_not_gt h1)
  have hne11 : e₁.1 0 ≠ a := fun hh => hne1
    (eq_of_x_eq_of_gp hGP hverts₁.1 hv (hh.trans hvx.symm)).symm
  have hne12 : e₁.2 0 ≠ a := fun hh => hne2
    (eq_of_x_eq_of_gp hGP hverts₁.2 hv (hh.trans hvx.symm)).symm
  have hne21 : e₂.1 0 ≠ a := fun hh => hne3
    (eq_of_x_eq_of_gp hGP hverts₂.1 hv (hh.trans hvx.symm)).symm
  have hne22 : e₂.2 0 ≠ a := fun hh => hne4
    (eq_of_x_eq_of_gp hGP hverts₂.2 hv (hh.trans hvx.symm)).symm
  have hstr₁ : e₁.1 0 < a ∧ a < e₁.2 0 ∨ e₁.2 0 < a ∧ a < e₁.1 0 :=
    straddle_of_crossing_of_no_endpoint hslab hslabR
      (lt_trans ha'a hax₁) hx₁a₁ he₁₁ hne11 hne12
  have he₁₀ : e₁ ∈ crossingEdges W ((a' + a) / 2) :=
    mem_crossingEdges_of_straddle_left hslab ha'₀ hx₀a he₁_edges hstr₁
  have hstr₂ : e₂.1 0 < a ∧ a < e₂.2 0 ∨ e₂.2 0 < a ∧ a < e₂.1 0 :=
    straddle_of_crossing_of_no_endpoint hslab hslabR
      (lt_trans ha'a hax₁) hx₁a₁ he₂₁ hne21 hne22
  have he₂₀ : e₂ ∈ crossingEdges W ((a' + a) / 2) :=
    mem_crossingEdges_of_straddle_left hslab ha'₀ hx₀a he₂_edges hstr₂
  have hltL : edgeY e₁ ((a' + a) / 2) < edgeY e₂ ((a' + a) / 2) := by
    have hvx₀ : ∀ v ∈ W.allVertices, v 0 ≠ (a' + a) / 2 :=
      fun v hvmem => vertex_x_ne_of_slab ha'₀ hx₀a hslabL' hvmem
    have hne_x₀ : edgeY e₁ ((a' + a) / 2) ≠ edgeY e₂ ((a' + a) / 2) :=
      edgeY_ne_of_mem_crossingEdges hvx₀ he₁₀ he₂₀ h₁₂
    rcases lt_trichotomy (edgeY e₁ ((a' + a) / 2))
      (edgeY e₂ ((a' + a) / 2)) with hcmp | hcmp | hcmp
    · exact hcmp
    · exact (hne_x₀ hcmp).elim
    · exact absurd (order_transfer_right hGP hslabL' hslabR' ha'₀ hx₀a
        hax₁ hx₁a₁ he₂₀ he₁₀ he₂₁ he₁₁ h₁₂.symm hcmp) (lt_asymm hltR)
  have hconsecL : ∀ e ∈ crossingEdges W ((a' + a) / 2),
      ¬ (edgeY e₁ ((a' + a) / 2) < edgeY e ((a' + a) / 2) ∧
        edgeY e ((a' + a) / 2) < edgeY e₂ ((a' + a) / 2)) := by
    intro e he hbet
    obtain ⟨hlow, hup⟩ := hbet
    have he_edges : e ∈ edges W := (mem_crossingEdges.mp he).1
    have hverts_e := mem_allVertices_of_mem_edges he_edges
    have hne_e1 : e₁ ≠ e := fun h =>
      ne_of_lt hlow (congrArg (fun e' => edgeY e' ((a' + a) / 2)) h)
    have hne_e2 : e ≠ e₂ := fun h =>
      ne_of_lt hup (congrArg (fun e' => edgeY e' ((a' + a) / 2)) h)
    have hle1 : edgeY e₁ a ≤ edgeY e a :=
      edgeY_le_edgeY_right_of_slab ha'₀ hx₀a hslabL' he₁₀ he hne_e1 hlow
    have hle2 : edgeY e a ≤ edgeY e₂ a :=
      edgeY_le_edgeY_right_of_slab ha'₀ hx₀a hslabL' he he₂₀ hne_e2 hup
    have hnv_e : e.1 0 ≠ e.2 0 := edge_x_ne_of_gp hGP he_edges
    have key : edgeY e a = v 1 → False := by
      intro hea
      rw [hea] at hle1 hle2
      rcases lt_or_eq_of_le hle1 with hlt1 | heq1
      · rcases lt_or_eq_of_le hle2 with hlt2 | heq2
        · exact (hstrad ⟨hlt1, hlt2⟩).elim
        · have hnv₂ : e₂.1 0 ≠ e₂.2 0 := edge_x_ne_of_gp hGP he₂_edges
          have hclosed₂ : e₂.1 0 ≤ a ∧ a ≤ e₂.2 0 ∨
              e₂.2 0 ≤ a ∧ a ≤ e₂.1 0 :=
            closed_range_of_mem_crossingEdges hslab ha'₀ hx₀a (Or.inr rfl)
              he₂₀
          have hmemv : v ∈ segment ℝ e₂.1 e₂.2 := by
            rw [mem_segment_iff_edgeY hnv₂, hvx]
            exact ⟨heq2, hclosed₂⟩
          rcases vertex_mem_segment_eq_endpoint he₂_edges hv hmemv with
            h | h
          · exact (hne3 h).elim
          · exact (hne4 h).elim
      · have hnv₁ : e₁.1 0 ≠ e₁.2 0 := edge_x_ne_of_gp hGP he₁_edges
        have hclosed₁ : e₁.1 0 ≤ a ∧ a ≤ e₁.2 0 ∨
            e₁.2 0 ≤ a ∧ a ≤ e₁.1 0 :=
          closed_range_of_mem_crossingEdges hslab ha'₀ hx₀a (Or.inr rfl)
            he₁₀
        have hmemv : v ∈ segment ℝ e₁.1 e₁.2 := by
          rw [mem_segment_iff_edgeY hnv₁, hvx]
          exact ⟨heq1.symm, hclosed₁⟩
        rcases vertex_mem_segment_eq_endpoint he₁_edges hv hmemv with h | h
        · exact (hne1 h).elim
        · exact (hne2 h).elim
    by_cases h1a : e.1 0 = a
    · have heqv : e.1 = v :=
        eq_of_x_eq_of_gp hGP hverts_e.1 hv (h1a.trans hvx.symm)
      have hea : edgeY e a = v 1 := by
        rw [← hvx]
        exact edgeY_eq_snd_of_endpoint hnv_e (Or.inl heqv)
      exact key hea
    · by_cases h2a : e.2 0 = a
      · have heqv : e.2 = v :=
          eq_of_x_eq_of_gp hGP hverts_e.2 hv (h2a.trans hvx.symm)
        have hea : edgeY e a = v 1 := by
          rw [← hvx]
          exact edgeY_eq_snd_of_endpoint hnv_e (Or.inr heqv)
        exact key hea
      · have hstr_e : e.1 0 < a ∧ a < e.2 0 ∨
            e.2 0 < a ∧ a < e.1 0 :=
          straddle_of_crossing_of_no_endpoint hslab hslabR ha'₀
            (lt_trans hx₀a haa₁) he h1a h2a
        have he₁ : e ∈ crossingEdges W ((a + a₁) / 2) :=
          mem_crossingEdges_of_straddle_right hslabR hax₁ hx₁a₁ he_edges
            hstr_e
        have hlowR : edgeY e₁ ((a + a₁) / 2) < edgeY e ((a + a₁) / 2) :=
          order_transfer_right hGP hslabL' hslabR' ha'₀ hx₀a hax₁ hx₁a₁ he₁₀
            he he₁₁ he₁ hne_e1 hlow
        have hupR : edgeY e ((a + a₁) / 2) < edgeY e₂ ((a + a₁) / 2) :=
          order_transfer_right hGP hslabL' hslabR' ha'₀ hx₀a hax₁ hx₁a₁ he
            he₂₀ he₁ he₂₁ hne_e2 hup
        exact (hconsecR e he₁ ⟨hlowR, hupR⟩).elim
  have hslabM : ∀ v ∈ W.allVertices, v 0 ≤ a' ∨ v 0 = a ∨ a₁ ≤ v 0 :=
    vertex_outside_of_isSlab_pair hslab hslabR
  have h1ord : edgeY e₁ a' ≤ edgeY e₂ a' :=
    edgeY_le_edgeY_left_of_slab ha'₀ hx₀a hslabL' he₁₀ he₂₀ h₁₂ hltL
  have h2ord : edgeY e₁ a₁ ≤ edgeY e₂ a₁ :=
    edgeY_le_edgeY_right_of_slab hax₁ hx₁a₁ hslabR' he₁₁ he₂₁ h₁₂ hltR
  have hnd : edgeY e₁ a' < edgeY e₂ a' ∨ edgeY e₁ a₁ < edgeY e₂ a₁ :=
    edgeY_nondegenerate_of_between (lt_trans ha'a haa₁).ne h1ord h2ord
      hltL
  have hcarR : (!₂[(a + a₁) / 2, yR] : plane) ∈
      (slabTrap a' a₁ e₁ e₂ (lt_trans ha'a haa₁) h1ord h2ord hnd).carrier :=
    mem_slabTrap_carrier_mk (lt_trans ha'a hax₁) hx₁a₁ hyRlo hyRhi
  have hfreeR : (!₂[(a + a₁) / 2, yR] : plane) ∈ W.freeSpace :=
    mem_slice.mp hyRmem
  have hmem : ∃ q ∈ (slabTrap a' a₁ e₁ e₂ (lt_trans ha'a haa₁) h1ord h2ord
      hnd).carrier, q ∈ W.freeSpace := ⟨_, hcarR, hfreeR⟩
  have hsub : (slabTrap a' a₁ e₁ e₂ (lt_trans ha'a haa₁) h1ord h2ord
      hnd).carrier ⊆ W.freeSpace :=
    slabTrap_carrier_subset_of_merge hGP ha'a haa₁ hslabM ha'₀ hx₀a hax₁
      hx₁a₁ he₁₀ he₂₀ he₁₁ he₂₁ hconsecL hconsecR hcrit hmem
  have hfreeL : ∃ y ∈ slice W ((a' + a) / 2),
      edgeY e₁ ((a' + a) / 2) < y ∧ y < edgeY e₂ ((a' + a) / 2) :=
    exists_height_mem_slice_of_carrier_subset hsub ha'₀ (lt_trans hx₀a haa₁)
      hltL
  have hcL : ConsecFreeAt W e₁ e₂ ((a' + a) / 2) :=
    ⟨he₁₀, he₂₀, h₁₂, hltL, hconsecL, hfreeL⟩
  exact hnomerge a' hslab ((a' + a) / 2) ha'₀ hx₀a ⟨hcL, hcrit⟩

/-- Two consecutive-free pairs sharing the lower edge at a vertex-free
abscissa share the upper edge. -/
theorem consecFreeAt_upper_unique {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x)
    {f e₂ e₂' : plane × plane}
    (h : ConsecFreeAt W f e₂ x) (h' : ConsecFreeAt W f e₂' x) :
    e₂ = e₂' := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min h.2.2.2.1 h'.2.2.2.1)
  exact (consecFreeAt_pair_unique hv h h' hy1
    (lt_of_lt_of_le hy2 (min_le_left _ _)) hy1
    (lt_of_lt_of_le hy2 (min_le_right _ _))).2

/-- Two consecutive-free pairs sharing the upper edge at a vertex-free
abscissa share the lower edge. -/
theorem consecFreeAt_lower_unique {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x)
    {e₁ e₁' g : plane × plane}
    (h : ConsecFreeAt W e₁ g x) (h' : ConsecFreeAt W e₁' g x) :
    e₁ = e₁' := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h.2.2.2.1 h'.2.2.2.1)
  exact (consecFreeAt_pair_unique hv h h'
    (lt_of_le_of_lt (le_max_left _ _) hy1) hy2
    (lt_of_le_of_lt (le_max_right _ _) hy1) hy2).1

/-- Two maximal face strips from the same left abscissa straddling a
common height share both edges. -/
theorem eq_of_isFaceTrap_straddle {W : Workspace}
    {e₁ e₂ e₁' e₂' : plane × plane} {a b b' : ℝ} {v : plane}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁' e₂' a b')
    (hlo : edgeY e₁ a < v 1) (hhi : v 1 < edgeY e₂ a)
    (hlo' : edgeY e₁' a < v 1) (hhi' : v 1 < edgeY e₂' a) :
    e₁ = e₁' ∧ e₂ = e₂' := by
  have hab : a < b := h.2.1.2.2.1
  have hab' : a < b' := h'.2.1.2.2.1
  have hall : ∀ᶠ t in nhdsWithin a (Ioi a), a < t ∧ t < b ∧ t < b' ∧
      edgeY e₁ t < v 1 ∧ v 1 < edgeY e₂ t ∧ edgeY e₁' t < v 1 ∧
      v 1 < edgeY e₂' t := by
    have hev : ∀ᶠ t in nhds a, t < b ∧ t < b' ∧ edgeY e₁ t < v 1 ∧
        v 1 < edgeY e₂ t ∧ edgeY e₁' t < v 1 ∧ v 1 < edgeY e₂' t :=
      (Filter.Eventually.and (Iio_mem_nhds hab)
        (Filter.Eventually.and (Iio_mem_nhds hab')
        ((Filter.Tendsto.eventually_lt_const hlo
          (continuous_edgeY e₁).continuousAt).and
        ((Filter.Tendsto.eventually_const_lt hhi
          (continuous_edgeY e₂).continuousAt).and
        ((Filter.Tendsto.eventually_lt_const hlo'
          (continuous_edgeY e₁').continuousAt).and
        (Filter.Tendsto.eventually_const_lt hhi'
          (continuous_edgeY e₂').continuousAt))))))
    have hev' : ∀ᶠ t in nhdsWithin a (Ioi a),
        (t < b ∧ t < b' ∧ edgeY e₁ t < v 1 ∧ v 1 < edgeY e₂ t ∧
          edgeY e₁' t < v 1 ∧ v 1 < edgeY e₂' t) ∧ a < t :=
      (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    filter_upwards [hev'] with t ht
    exact ⟨ht.2, ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.1.2.2.2.1,
      ht.1.2.2.2.2.1, ht.1.2.2.2.2.2⟩
  obtain ⟨t, hat, htb, htb', ht1, ht2, ht3, ht4⟩ := hall.exists
  have hp0 : ((!₂[t, v 1] : plane)) 0 = t := rfl
  have hp1 : ((!₂[t, v 1] : plane)) 1 = v 1 := rfl
  have hmem : (!₂[t, v 1] : plane) ∈ (faceTrapOf W e₁ e₂ a b h).carrier := by
    rw [mem_faceTrapOf_carrier, hp0, hp1]
    exact ⟨hat, htb, ht1, ht2⟩
  have hmem' : (!₂[t, v 1] : plane) ∈
      (faceTrapOf W e₁' e₂' a b' h').carrier := by
    rw [mem_faceTrapOf_carrier, hp0, hp1]
    exact ⟨hat, htb', ht3, ht4⟩
  obtain ⟨he1, he2, -, -⟩ := eq_of_mem_faceTrap_carriers h h' hmem hmem'
  exact ⟨he1, he2⟩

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
private theorem map_snd_cyclicEdgesAux (first : plane) :
    ∀ vs : List plane, vs ≠ [] →
      (cyclicEdgesAux first vs).map Prod.snd = vs.tail ++ [first] := by
  intro vs
  induction vs with
  | nil => intro h; exact absurd rfl h
  | cons v vs ih =>
    intro _
    cases vs with
    | nil => simp [cyclicEdgesAux]
    | cons w ws => simp [cyclicEdgesAux, ih]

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

/-- Edge pairs that start a strip at `a`: both edges from `edges W` with
`StartPair` holding there. -/
noncomputable def startPairsAt (W : Workspace) (a : ℝ) :
    Finset ((plane × plane) × (plane × plane)) :=
  open Classical in
    ((edges W).toFinset ×ˢ (edges W).toFinset).filter
      fun p => StartPair W p.1 p.2 a

/-- Membership in `startPairsAt` unfolds to the edge and `StartPair`
conditions. -/
theorem mem_startPairsAt {W : Workspace} {a : ℝ}
    {p : (plane × plane) × (plane × plane)} :
    p ∈ startPairsAt W a ↔
      p.1 ∈ edges W ∧ p.2 ∈ edges W ∧ StartPair W p.1 p.2 a := by
  simp only [startPairsAt, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, and_assoc]

/-- A start pair at the left end of a slab is consecutive and free at the
slab midpoint. -/
private theorem consecFreeAt_of_mem_startPairsAt {W : Workspace}
    {a a₁ : ℝ} (hslab : IsSlab W a a₁)
    {p : (plane × plane) × (plane × plane)} (hp : p ∈ startPairsAt W a) :
    ConsecFreeAt W p.1 p.2 ((a + a₁) / 2) := by
  obtain ⟨-, -, hstart⟩ := mem_startPairsAt.mp hp
  obtain ⟨b, hsc⟩ := hstart.2.1
  obtain ⟨-, hb, hab, hinter, -⟩ := hsc
  obtain ⟨-, -, haa₁, hnone⟩ := hslab
  have ha₁b : a₁ ≤ b := le_of_not_gt fun hlt => hnone b hb ⟨hab, hlt⟩
  have ham : a < (a + a₁) / 2 := by linarith
  have hma₁ : (a + a₁) / 2 < a₁ := by linarith
  have hmb : (a + a₁) / 2 < b := lt_of_lt_of_le hma₁ ha₁b
  have hmnc : (a + a₁) / 2 ∉ critX W :=
    fun hmem => hnone _ hmem ⟨ham, hma₁⟩
  exact hinter _ ham hmb hmnc

/-- Face quadruples starting at `a` inject into the start pairs at `a` by
dropping the right endpoint. -/
theorem card_filter_faceQuadruples_le_startPairsAt (W : Workspace)
    (a : ℝ) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤
      (startPairsAt W a).card := by
  have hget : ∀ q ∈ ((faceQuadruples W).filter (fun q => q.2.2.1 = a)),
      q.1 ∈ edges W ∧ q.2.1 ∈ edges W ∧ q.2.2.1 = a ∧
        IsFaceTrap W q.1 q.2.1 a q.2.2.2 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqmem, hqa⟩ := hq
    obtain ⟨he₁, he₂, -, -, hface⟩ := mem_faceQuadruples.mp hqmem
    exact ⟨he₁, he₂, hqa, by rw [← hqa]; exact hface⟩
  have hmaps : Set.MapsTo
      (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => (q.1, q.2.1))
      ↑((faceQuadruples W).filter (fun q => q.2.2.1 = a))
      ↑(startPairsAt W a) := by
    intro q hq
    obtain ⟨he₁, he₂, -, hface⟩ := hget q (Finset.mem_coe.mp hq)
    rw [Finset.mem_coe, mem_startPairsAt]
    exact ⟨he₁, he₂, hface.1⟩
  have hinj : Set.InjOn
      (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => (q.1, q.2.1))
      ↑((faceQuadruples W).filter (fun q => q.2.2.1 = a)) := by
    intro q hq q' hq' heq
    obtain ⟨-, -, hqa, h1⟩ := hget q (Finset.mem_coe.mp hq)
    obtain ⟨-, -, hqa', hface'⟩ := hget q' (Finset.mem_coe.mp hq')
    rw [Prod.mk.injEq] at heq
    obtain ⟨heq₁, heq₂⟩ := heq
    have h2 : IsFaceTrap W q.1 q.2.1 a q'.2.2.2 := by
      rw [heq₁, heq₂]
      exact hface'
    have huniq : q.2.2.2 = q'.2.2.2 := isFaceTrap_unique_right h1 h2
    have hleft : q.2.2.1 = q'.2.2.1 := by rw [hqa, hqa']
    exact Prod.ext heq₁ (Prod.ext heq₂ (Prod.ext hleft huniq))
  exact Finset.card_le_card_of_injOn
    (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => (q.1, q.2.1))
    hmaps hinj

/-- Start pairs at the left end of a slab inject into the crossing edges at
the slab midpoint by taking the lower edge, so there are at most
`W.vertexCount` of them. -/
theorem card_startPairsAt_le_vertexCount {W : Workspace} {a a₁ : ℝ}
    (hslab : IsSlab W a a₁) :
    (startPairsAt W a).card ≤ W.vertexCount := by
  have haa₁ : a < a₁ := hslab.2.2.1
  have ham : a < (a + a₁) / 2 := by linarith
  have hma₁ : (a + a₁) / 2 < a₁ := by linarith
  have hv : ∀ v ∈ W.allVertices, v 0 ≠ (a + a₁) / 2 :=
    fun v hvmem => vertex_x_ne_of_slab ham hma₁
      (vertex_outside_of_isSlab hslab) hvmem
  have hmaps : Set.MapsTo
      (fun p : (plane × plane) × (plane × plane) => p.1)
      ↑(startPairsAt W a)
      ↑((crossingEdges W ((a + a₁) / 2)).toFinset) := by
    intro p hp
    have hc : ConsecFreeAt W p.1 p.2 ((a + a₁) / 2) :=
      consecFreeAt_of_mem_startPairsAt hslab hp
    rw [Finset.mem_coe, List.mem_toFinset]
    exact hc.1
  have hinj : Set.InjOn
      (fun p : (plane × plane) × (plane × plane) => p.1)
      ↑(startPairsAt W a) := by
    intro p hp p' hp' heq
    have hc : ConsecFreeAt W p.1 p.2 ((a + a₁) / 2) :=
      consecFreeAt_of_mem_startPairsAt hslab hp
    have hc' : ConsecFreeAt W p'.1 p'.2 ((a + a₁) / 2) :=
      consecFreeAt_of_mem_startPairsAt hslab hp'
    have heq1 : p.1 = p'.1 := heq
    have hc'' : ConsecFreeAt W p.1 p'.2 ((a + a₁) / 2) := by
      rw [heq1]
      exact hc'
    have heq2 : p.2 = p'.2 := consecFreeAt_upper_unique hv hc hc''
    exact Prod.ext heq1 heq2
  calc (startPairsAt W a).card
      ≤ ((crossingEdges W ((a + a₁) / 2)).toFinset).card :=
        Finset.card_le_card_of_injOn
          (fun p : (plane × plane) × (plane × plane) => p.1) hmaps hinj
    _ ≤ (crossingEdges W ((a + a₁) / 2)).length :=
        List.toFinset_card_le _
    _ ≤ (edges W).length := List.length_filter_le _ _
    _ = W.vertexCount := length_edges W

/-- The fiber of face quadruples over the left end of a slab is bounded by
the vertex count. -/
theorem card_filter_faceQuadruples_le_vertexCount {W : Workspace}
    {a a₁ : ℝ} (hslab : IsSlab W a a₁) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤
      W.vertexCount := by
  exact le_trans (card_filter_faceQuadruples_le_startPairsAt W a)
    (card_startPairsAt_le_vertexCount hslab)

/-- At most five edge pairs start a strip at a critical abscissa with a slab on the left. -/
theorem card_startPairsAt_le_five {W : Workspace}
    (hGP : W.GeneralPosition) {a' a : ℝ}
    (hslabL : IsSlab W a' a) :
    (startPairsAt W a).card ≤ 5 := by
  obtain ⟨v, ⟨hvmem, hvx⟩, _⟩ :=
    existsUnique_vertex_of_mem_critX hGP hslabL.2.1
  rcases (startPairsAt W a).eq_empty_or_nonempty with hempty | hnonempty
  · rw [hempty]; simp
  obtain ⟨p₀, hp₀⟩ := hnonempty
  obtain ⟨-, -, hstart₀⟩ := mem_startPairsAt.mp hp₀
  obtain ⟨b₀, hb₀sc⟩ := hstart₀.2.1
  obtain ⟨a₁, hslabR, -⟩ :=
    exists_isSlab_right hslabL.2.1 hb₀sc.2.1 hb₀sc.2.2.1
  have haa₁ : a < a₁ := hslabR.2.2.1
  have ham : a < (a + a₁) / 2 := by linarith
  have hma₁ : (a + a₁) / 2 < a₁ := by linarith
  have hv : ∀ w ∈ W.allVertices, w 0 ≠ (a + a₁) / 2 :=
    fun w hwm => vertex_x_ne_of_slab ham hma₁
      (vertex_outside_of_isSlab hslabR) hwm
  have hmem_inc : ∀ e ∈ edges W, v = e.1 ∨ v = e.2 →
      e ∈ ((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset := by
    intro e he hinc
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rcases hinc with h | h
    · exact ⟨he, Or.inl h.symm⟩
    · exact ⟨he, Or.inr h.symm⟩
  have hinc_card :
      (((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset).card ≤ 2 :=
    (List.toFinset_card_le _).trans (length_filter_incident_edges_le hGP v)
  set S₀ := (startPairsAt W a).filter
    (fun p => edgeY p.1 a < v 1 ∧ v 1 < edgeY p.2 a)
  set S₁ := (startPairsAt W a).filter
    (fun p => v = p.1.1 ∨ v = p.1.2)
  set S₂ := (startPairsAt W a).filter
    (fun p => v = p.2.1 ∨ v = p.2.2)
  have hsub : startPairsAt W a ⊆ S₀ ∪ S₁ ∪ S₂ := by
    intro p hp
    obtain ⟨-, -, hstart⟩ := mem_startPairsAt.mp hp
    rcases startPair_straddle_or_incident hGP hstart hslabL hvmem hvx with
      h | h | h | h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inl h⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inr h⟩))))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inl h⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inr h⟩))
  have h0 : S₀.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp p' hp'
    obtain ⟨hpmem, hlo, hhi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpmem', hlo', hhi'⟩ := Finset.mem_filter.mp hp'
    obtain ⟨-, -, hstart⟩ := mem_startPairsAt.mp hpmem
    obtain ⟨-, -, hstart'⟩ := mem_startPairsAt.mp hpmem'
    obtain ⟨b, hb⟩ := exists_isFaceTrap_of_startPair hstart
    obtain ⟨b', hb'⟩ := exists_isFaceTrap_of_startPair hstart'
    obtain ⟨he1, he2⟩ :=
      eq_of_isFaceTrap_straddle hb hb' hlo hhi hlo' hhi'
    exact Prod.ext he1 he2
  have h1 : S₁.card ≤ 2 := by
    have hmaps : Set.MapsTo
        (fun p : (plane × plane) × (plane × plane) => p.1) ↑S₁
        ↑(((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset) := by
      intro p hp
      obtain ⟨hpmem, hinc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨he1, -, -⟩ := mem_startPairsAt.mp hpmem
      exact Finset.mem_coe.mpr (hmem_inc p.1 he1 hinc)
    have hinj : Set.InjOn
        (fun p : (plane × plane) × (plane × plane) => p.1) ↑S₁ := by
      intro p hp p' hp' heq
      have hpmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hpmem' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
      have hc := consecFreeAt_of_mem_startPairsAt hslabR hpmem
      have hc' := consecFreeAt_of_mem_startPairsAt hslabR hpmem'
      have heq1 : p.1 = p'.1 := heq
      have hc'' : ConsecFreeAt W p.1 p'.2 ((a + a₁) / 2) := by
        rw [heq1]
        exact hc'
      have heq2 : p.2 = p'.2 := consecFreeAt_upper_unique hv hc hc''
      exact Prod.ext heq1 heq2
    calc S₁.card
        ≤ (((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 2 := hinc_card
  have h2 : S₂.card ≤ 2 := by
    have hmaps : Set.MapsTo
        (fun p : (plane × plane) × (plane × plane) => p.2) ↑S₂
        ↑(((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset) := by
      intro p hp
      obtain ⟨hpmem, hinc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨-, he2, -⟩ := mem_startPairsAt.mp hpmem
      exact Finset.mem_coe.mpr (hmem_inc p.2 he2 hinc)
    have hinj : Set.InjOn
        (fun p : (plane × plane) × (plane × plane) => p.2) ↑S₂ := by
      intro p hp p' hp' heq
      have hpmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hpmem' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
      have hc := consecFreeAt_of_mem_startPairsAt hslabR hpmem
      have hc' := consecFreeAt_of_mem_startPairsAt hslabR hpmem'
      have heq2 : p.2 = p'.2 := heq
      have hc'' : ConsecFreeAt W p'.1 p.2 ((a + a₁) / 2) := by
        rw [heq2]
        exact hc'
      have heq1 : p.1 = p'.1 := consecFreeAt_lower_unique hv hc hc''
      exact Prod.ext heq1 heq2
    calc S₂.card
        ≤ (((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 2 := hinc_card
  calc (startPairsAt W a).card
      ≤ (S₀ ∪ S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₀.card + S₁.card + S₂.card := by
        have h01 := Finset.card_union_le S₀ S₁
        have h012 := Finset.card_union_le (S₀ ∪ S₁) S₂
        omega
    _ ≤ 5 := by omega

/-- At most five face quadruples start at a critical abscissa with a slab on the left. -/
theorem card_filter_faceQuadruples_le_five {W : Workspace}
    (hGP : W.GeneralPosition) {a' a : ℝ}
    (hslabL : IsSlab W a' a) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤ 5 := by
  exact le_trans (card_filter_faceQuadruples_le_startPairsAt W a)
    (card_startPairsAt_le_five hGP hslabL)

/-- The face quadruple count is the sum of the fiber counts over the critical
abscissas, since every quadruple starts at a critical abscissa. -/
private theorem card_faceQuadruples_eq_sum_fiber (W : Workspace) :
    (faceQuadruples W).card =
      ∑ a ∈ (critX W).toFinset,
        ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card := by
  have hmaps : Set.MapsTo
      (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => q.2.2.1)
      ↑(faceQuadruples W) ↑((critX W).toFinset) := by
    intro q hq
    have hmem := (mem_faceQuadruples.mp hq).2.2.1
    exact List.mem_toFinset.mpr hmem
  exact Finset.card_eq_sum_card_fiberwise hmaps

/-- The fiber over any abscissa is bounded by the vertex count: on a
nonempty fiber the right slab comes from a member quadruple strip end. -/
private theorem card_fiber_le_vertexCount (W : Workspace) {a₀ : ℝ} :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a₀)).card ≤
      W.vertexCount := by
  by_cases hnonempty :
      ((faceQuadruples W).filter (fun q => q.2.2.1 = a₀)).Nonempty
  · obtain ⟨q, hq⟩ := hnonempty
    rw [Finset.mem_filter] at hq
    obtain ⟨hqmem, hqa⟩ := hq
    obtain ⟨-, -, -, -, hface⟩ := mem_faceQuadruples.mp hqmem
    rw [hqa] at hface
    obtain ⟨ha₀, hb', hlt, -, -⟩ := hface.2.1
    obtain ⟨a₁, hslab, -⟩ := exists_isSlab_right ha₀ hb' hlt
    exact card_filter_faceQuadruples_le_vertexCount hslab
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
    exact Nat.zero_le _

/-- A fiber over a non-least critical abscissa has at most five quadruples:
a smaller critical abscissa supplies the left slab. -/
private theorem card_fiber_le_five (W : Workspace)
    (hGP : W.GeneralPosition) {a₀ a : ℝ} (ha₀ : a₀ ∈ critX W)
    (ha : a ∈ critX W) (hlt : a₀ < a) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤ 5 := by
  obtain ⟨a', hslab, -⟩ := exists_isSlab_left ha₀ ha hlt
  exact card_filter_faceQuadruples_le_five hGP hslab

/-- The face quadruple count is at most six times the vertex count: the
least fiber uses the vertex bound, the rest use five each, and critical
abscissas number at most the vertices. -/
private theorem card_faceQuadruples_le (W : Workspace)
    (hGP : W.GeneralPosition) :
    (faceQuadruples W).card ≤ W.vertexCount + 5 * W.vertexCount := by
  rw [card_faceQuadruples_eq_sum_fiber W]
  by_cases hC : ((critX W).toFinset).Nonempty
  · obtain ⟨a₀, ha₀S, hmin⟩ := Finset.exists_min_image _ id hC
    have ha₀ : a₀ ∈ critX W := List.mem_toFinset.mp ha₀S
    have hsplit : ((faceQuadruples W).filter (fun q => q.2.2.1 = a₀)).card +
          ∑ x ∈ ((critX W).toFinset).erase a₀,
            ((faceQuadruples W).filter (fun q => q.2.2.1 = x)).card =
          ∑ a ∈ (critX W).toFinset,
            ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card :=
      Finset.add_sum_erase _
        (fun a => ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card)
        ha₀S
    have hle0 := card_fiber_le_vertexCount (a₀ := a₀) W
    have hrest : ∑ x ∈ ((critX W).toFinset).erase a₀,
          ((faceQuadruples W).filter (fun q => q.2.2.1 = x)).card ≤
          5 * W.vertexCount := by
      have hsum : ∑ x ∈ ((critX W).toFinset).erase a₀,
              ((faceQuadruples W).filter (fun q => q.2.2.1 = x)).card ≤
              (((critX W).toFinset).erase a₀).card * 5 := by
        apply Finset.sum_le_card_nsmul
        intro x hx
        rw [Finset.mem_erase] at hx
        have hxmem : x ∈ critX W := List.mem_toFinset.mp hx.2
        have hle : a₀ ≤ x := hmin x hx.2
        have hne : a₀ ≠ x := fun h => hx.1 h.symm
        have hlt : a₀ < x := lt_of_le_of_ne hle hne
        exact card_fiber_le_five W hGP ha₀ hxmem hlt
      have hcard : (((critX W).toFinset).erase a₀).card ≤ W.vertexCount :=
        Finset.card_erase_le.trans
          ((List.toFinset_card_le _).trans (length_critX_le W))
      omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simp

/-- The assembled decomposition has at most eight cells per vertex. -/
theorem verticalTrapDecomp_card_le {W : Workspace}
    (hGP : W.GeneralPosition) :
    (verticalTrapDecomp W hGP).m + (verticalTrapDecomp W hGP).k ≤
      8 * W.vertexCount := by
  have hm : (verticalTrapDecomp W hGP).m = (faceTrapList W).length := rfl
  have hk : (verticalTrapDecomp W hGP).k = (wallList W).length := rfl
  rw [hm, length_faceTrapList W]
  have hfaces := card_faceQuadruples_le W hGP
  have hwalls := length_wallList_le W
  omega

/-- The assembled cell count is bounded by a uniform linear function of the
vertex count. -/
theorem exists_uniform_card_le :
    ∃ K C : ℕ, ∀ (W : Workspace) (hGP : W.GeneralPosition),
      (verticalTrapDecomp W hGP).m + (verticalTrapDecomp W hGP).k ≤
        K * W.vertexCount + C :=
  ⟨8, 0, fun _ hGP => verticalTrapDecomp_card_le hGP⟩

end Cslib.Planning.MotionPlanning.VerticalDecomposition
