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
  (Isometry.of_dist_eq (fun s t => by rw [pt_vert_dist, Real.dist_eq])).continuous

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
  have hp0 : (!₂[x, y] : plane) 0 = x := pt_apply_zero x y
  have hp1 : (!₂[x, y] : plane) 1 = y := pt_apply_one x y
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

end Cslib.Planning.MotionPlanning.VerticalDecomposition
