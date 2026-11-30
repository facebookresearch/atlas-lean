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
# Vertical decomposition: vertical slices of free space

Vertical slices of free space, the first step toward assembling the trapezoidal
cells of LaValle's vertical decomposition (Planning Algorithms, Sec. 6.2.2)
from the vertex walls.
This module proves slice foundations and packages slab regions between two
edges as trapezoidal cells; the full cell enumeration, exact coverage, and
the uniform count come later.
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
    rcases hbounds with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hleft : e.1 0 = x
      · exact absurd hleft (hv e.1 hmem.1)
      · by_cases hright : x = e.2 0
        · exact absurd hright.symm (hv e.2 hmem.2)
        · exact Or.inl ⟨lt_of_le_of_ne h1 hleft, lt_of_le_of_ne h2 hright⟩
    · by_cases hleft : e.2 0 = x
      · exact absurd hleft (hv e.2 hmem.2)
      · by_cases hright : x = e.1 0
        · exact absurd hright.symm (hv e.1 hmem.1)
        · exact Or.inr ⟨lt_of_le_of_ne h1 hleft, lt_of_le_of_ne h2 hright⟩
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

/-- Trapezoid cell over `[a, b]` between the lines of two edges. -/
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
theorem eq_of_mem_segment_of_not_mem_allVertices {W : Workspace}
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
  exact h₁₂ (eq_of_mem_segment_of_not_mem_allVertices he₁ he₂ hp₁ hp₂ hpv)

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
  have hcont : Continuous fun t : ℝ => edgeY e₂ t - edgeY e₁ t := by
    have h2 : Continuous ⇑(affineEdge e₂) :=
      AffineMap.continuous_of_finiteDimensional _
    have h1 : Continuous ⇑(affineEdge e₁) :=
      AffineMap.continuous_of_finiteDimensional _
    have hc : Continuous fun t : ℝ => affineEdge e₂ t - affineEdge e₁ t :=
      h2.sub h1
    simpa only [affineEdge_apply] using hc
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
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isBounded_freeSpace W)
  by_cases hne : (slice W x).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    refine ⟨y₀ + C, fun y hy => ?_⟩
    have h1 : (!₂[x, y] : plane) ∈ W.freeSpace := mem_slice.mp hy
    have h2 : (!₂[x, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀
    have hdist := hC h1 h2
    rw [dist_mkPoint_left] at hdist
    have hle : y - y₀ ≤ C := (abs_le.mp hdist).2
    linarith
  · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hne⟩

/-- Slices of bounded free space are bounded below. -/
theorem bddBelow_slice (W : Workspace) (x : ℝ) : BddBelow (slice W x) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isBounded_freeSpace W)
  by_cases hne : (slice W x).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    refine ⟨y₀ - C, fun y hy => ?_⟩
    have h1 : (!₂[x, y] : plane) ∈ W.freeSpace := mem_slice.mp hy
    have h2 : (!₂[x, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀
    have hdist := hC h1 h2
    rw [dist_mkPoint_left] at hdist
    have hle : -C ≤ y - y₀ := (abs_le.mp hdist).1
    linarith
  · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hne⟩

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
end Cslib.Planning.MotionPlanning.VerticalDecomposition
