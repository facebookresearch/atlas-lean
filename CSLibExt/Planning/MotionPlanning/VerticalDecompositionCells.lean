/-
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
This source code is licensed under the license found in the LICENSE file in
the root directory of this source tree.
-/
module

public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Continuous

/-!
Vertical slices of free space, the first step toward assembling the trapezoidal
cells of LaValle's vertical decomposition (Planning Algorithms, Sec. 6.2.2)
from the vertex walls; this module proves only slice foundations (cells and
the count come later).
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
    Continuous fun y : ℝ => (!₂[x, y] : plane) := by
  have hdist : ∀ s t : ℝ,
      dist (!₂[x, s] : plane) (!₂[x, t] : plane) = dist s t := by
    intro s t
    rw [pt_vert_dist, Real.dist_eq]
  have hlip : LipschitzWith 1 (fun y : ℝ => (!₂[x, y] : plane)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hdist s t]
    simp
  exact hlip.continuous

/-- Slices of open free space are open, as preimages under a continuous map. -/
theorem isOpen_slice (W : Workspace) (x : ℝ) : IsOpen (slice W x) :=
  IsOpen.preimage (continuous_slice_line x) W.isOpen_freeSpace

/-- Y-coordinate of the line through edge `e` at x-coordinate `x`. -/
noncomputable def edgeY (e : plane × plane) (x : ℝ) : ℝ :=
  e.1 1 + (x - e.1 0) * (e.2 1 - e.1 1) / (e.2 0 - e.1 0)

/-- A point lies on a non-vertical segment iff its line equation holds and its
x-coordinate lies between the endpoints. -/
theorem mem_segment_iff_edgeY {e : plane × plane}
    (hne : e.1 0 ≠ e.2 0) {p : plane} :
    p ∈ segment ℝ e.1 e.2 ↔
      p 1 = edgeY e (p 0) ∧
        (e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
          e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0) := by
  have hden : e.2 0 - e.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [segment_eq_image]
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩
    have h0 : p 0 = (1 - θ) * e.1 0 + θ * e.2 0 := by
      have h := congrArg (fun q : plane => q 0) hθ
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
    have h1 : p 1 = (1 - θ) * e.1 1 + θ * e.2 1 := by
      have h := congrArg (fun q : plane => q 1) hθ
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
    have hsub : p 0 - e.1 0 = θ * (e.2 0 - e.1 0) := by
      linear_combination h0
    have hθeq : θ = (p 0 - e.1 0) / (e.2 0 - e.1 0) := by
      rw [eq_div_iff hden]
      exact hsub.symm
    have hsub1 : p 1 - e.1 1 = θ * (e.2 1 - e.1 1) := by
      linear_combination h1
    have hy : p 1 = edgeY e (p 0) := by
      have h1' : p 1 = e.1 1 + θ * (e.2 1 - e.1 1) := by
        linear_combination hsub1
      rw [h1', hθeq]
      unfold edgeY
      rw [div_mul_eq_mul_div]
    refine ⟨hy, ?_⟩
    by_cases hle : e.1 0 ≤ e.2 0
    · left
      constructor <;> nlinarith [h0, hθ0, hθ1, hle]
    · right
      have hle' : e.2 0 ≤ e.1 0 := le_of_lt (lt_of_not_ge hle)
      constructor <;> nlinarith [h0, hθ0, hθ1, hle']
  · rintro ⟨hy, hbounds⟩
    set θ : ℝ := (p 0 - e.1 0) / (e.2 0 - e.1 0) with hθdef
    have hθmem : 0 ≤ θ ∧ θ ≤ 1 := by
      rcases hbounds with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : e.1 0 < e.2 0 :=
          lt_of_le_of_ne (le_trans h1 h2) hne
        have hden_pos : 0 < e.2 0 - e.1 0 := sub_pos.mpr hlt
        have hnum_nonneg : 0 ≤ p 0 - e.1 0 := sub_nonneg.mpr h1
        have hnum_le : p 0 - e.1 0 ≤ e.2 0 - e.1 0 :=
          sub_le_sub_right h2 _
        constructor
        · exact div_nonneg hnum_nonneg hden_pos.le
        · exact (div_le_one hden_pos).mpr hnum_le
      · have hlt : e.2 0 < e.1 0 :=
          lt_of_le_of_ne (le_trans h1 h2) (Ne.symm hne)
        have hden_neg : e.2 0 - e.1 0 < 0 := sub_neg.mpr hlt
        have hnum_nonpos : p 0 - e.1 0 ≤ 0 := sub_nonpos.mpr h2
        have hden_le : e.2 0 - e.1 0 ≤ p 0 - e.1 0 :=
          sub_le_sub_right h1 _
        constructor
        · exact div_nonneg_of_nonpos hnum_nonpos hden_neg.le
        · exact (div_le_one_of_neg hden_neg).mpr hden_le
    refine ⟨θ, hθmem, ?_⟩
    ext i
    fin_cases i
    · change ((1 - θ) • e.1 + θ • e.2) 0 = p 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hθdef]
      field_simp
      ring
    · change ((1 - θ) • e.1 + θ • e.2) 1 = p 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hθdef]
      rw [hy]
      unfold edgeY
      field_simp
      ring

/-- Unfolding lemma for `boundary` membership. -/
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
  rw [frontier, mem_sdiff] at hy
  obtain ⟨hycl, hynint⟩ := hy
  have hcont : Continuous fun y : ℝ => (!₂[x, y] : plane) :=
    continuous_slice_line x
  have hsub_cl : closure (slice W x) ⊆
      (fun y : ℝ => (!₂[x, y] : plane)) ⁻¹' closure W.freeSpace := by
    apply closure_minimal
    · intro z hz
      simp only [mem_preimage, mem_slice] at hz ⊢
      exact subset_closure hz
    · exact IsClosed.preimage hcont isClosed_closure
  have hmem_cl : (!₂[x, y] : plane) ∈ closure W.freeSpace :=
    hsub_cl hycl
  have hinter_sub : (fun y : ℝ => (!₂[x, y] : plane)) ⁻¹'
      interior W.freeSpace ⊆ interior (slice W x) := by
    apply interior_maximal
    · intro z hz
      simp only [mem_preimage, mem_slice] at hz ⊢
      exact interior_subset hz
    · exact IsOpen.preimage hcont isOpen_interior
  have hmem_nint : (!₂[x, y] : plane) ∉ interior W.freeSpace := by
    intro hmem
    exact hynint (hinter_sub hmem)
  have hfront : (!₂[x, y] : plane) ∈ frontier W.freeSpace := by
    rw [frontier, mem_sdiff]
    exact ⟨hmem_cl, hmem_nint⟩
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

/-- The frontier of a slice is covered by a finite set of edge heights, of size
at most the vertex count. -/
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

end Cslib.Planning.MotionPlanning.VerticalDecomposition
