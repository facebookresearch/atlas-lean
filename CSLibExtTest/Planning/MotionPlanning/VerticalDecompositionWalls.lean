/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls
public meta import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Vertical decomposition walls tests

Wall facts for `CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls`
on the slanted-triangle workspace. The slanted-triangle fixture block below is
reproved here from the same definitions in `CSLibExtTest.Planning.MotionPlanning.PolygonalWorkspace`
(test fixtures are module-private there); only the wall assertions after it
are new.
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning.VerticalDecompositionWallsTests

open Set Cslib.Planning.MotionPlanning Cslib.Planning.MotionPlanning.PolygonalWorkspace
  Cslib.Planning.MotionPlanning.VerticalCells
  Cslib.Planning.MotionPlanning.VerticalDecomposition

def slA : plane := !₂[0, 0]
def slB : plane := !₂[3, 1]
def slC : plane := !₂[4, 3]
def slD : plane := !₂[1, 2]

def slantTriVerts : List plane := [slA, slB, slC]
def slantTriRegion : Set plane :=
  {p | p 0 - 3 * p 1 ≤ 0 ∧ 2 * p 0 - p 1 ≤ 5 ∧ 0 ≤ 3 * p 0 - 4 * p 1}
def slantTriInterior : Set plane :=
  {p | p 0 - 3 * p 1 < 0 ∧ 2 * p 0 - p 1 < 5 ∧ 0 < 3 * p 0 - 4 * p 1}
def triInteriorPoint : plane := !₂[2, 1]

theorem len_ge_slantTriVerts : 3 ≤ slantTriVerts.length := by
  simp [slantTriVerts]

theorem coord_cont0 : Continuous (fun p : plane => p 0) :=
  PiLp.continuous_apply 2 _ 0
theorem coord_cont1 : Continuous (fun p : plane => p 1) :=
  PiLp.continuous_apply 2 _ 1

theorem isClosed_slantTriRegion : IsClosed slantTriRegion := by
  unfold slantTriRegion
  exact IsClosed.inter
    (isClosed_le (coord_cont0.sub (coord_cont1.const_mul 3)) continuous_const)
    (IsClosed.inter
      (isClosed_le ((coord_cont0.const_mul 2).sub coord_cont1) continuous_const)
      (isClosed_le continuous_const
        ((coord_cont0.const_mul 3).sub (coord_cont1.const_mul 4))))

theorem isBounded_slantTriRegion : Bornology.IsBounded slantTriRegion := by
  have hsub : slantTriRegion ⊆ Metric.closedBall (0 : plane) 5 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : p 0 - 3 * p 1 ≤ 0 := hp.1
    have h2 : 2 * p 0 - p 1 ≤ 5 := hp.2.1
    have h3 : 0 ≤ 3 * p 0 - 4 * p 1 := hp.2.2
    have hx0 : 0 ≤ p 0 := by linarith
    have hx4 : p 0 ≤ 4 := by linarith
    have hy0 : 0 ≤ p 1 := by linarith
    have hy3 : p 1 ≤ 3 := by linarith
    have hsq0 : (p 0) ^ 2 ≤ 16 := by nlinarith [hx0, hx4]
    have hsq1 : (p 1) ^ 2 ≤ 9 := by nlinarith [hy0, hy3]
    have hnorm := EuclideanSpace.norm_sq_eq p
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hnorm
    have hle : ‖p‖ ^ 2 ≤ 25 := by linarith [hnorm, hsq0, hsq1]
    have hnn : 0 ≤ ‖p‖ := norm_nonneg _
    nlinarith [hle, hnn]
  exact Metric.isBounded_closedBall.subset hsub

theorem isOpen_slantTriInterior : IsOpen slantTriInterior := by
  unfold slantTriInterior
  exact IsOpen.inter
    (isOpen_lt (coord_cont0.sub (coord_cont1.const_mul 3))
      (continuous_const : Continuous fun _ : plane => (0 : ℝ)))
    (IsOpen.inter
      (isOpen_lt ((coord_cont0.const_mul 2).sub coord_cont1)
        (continuous_const : Continuous fun _ : plane => (5 : ℝ)))
      (isOpen_lt (continuous_const : Continuous fun _ : plane => (0 : ℝ))
        ((coord_cont0.const_mul 3).sub (coord_cont1.const_mul 4))))

theorem slantTriInterior_subset_region : slantTriInterior ⊆ slantTriRegion := by
  intro p hp
  exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩

theorem interiorPoint_mem_slantTriInterior : triInteriorPoint ∈ slantTriInterior := by
  have h0 : triInteriorPoint 0 = 2 := by simp [triInteriorPoint]
  have h1 : triInteriorPoint 1 = 1 := by simp [triInteriorPoint]
  show _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, h1]; norm_num
  · rw [h0, h1]; norm_num
  · rw [h0, h1]; norm_num

theorem interiorNonempty_slantTriRegion : (interior slantTriRegion).Nonempty := by
  have hsub := interior_maximal slantTriInterior_subset_region
    isOpen_slantTriInterior
  exact ⟨triInteriorPoint, hsub interiorPoint_mem_slantTriInterior⟩

theorem slA_ne_slB : slA ≠ slB := by
  intro h
  have h0 := congrArg (fun p : plane => p 0) h
  simp [slA, slB] at h0
theorem slA_ne_slC : slA ≠ slC := by
  intro h
  have h0 := congrArg (fun p : plane => p 0) h
  simp [slA, slC] at h0
theorem slB_ne_slC : slB ≠ slC := by
  intro h
  have h0 := congrArg (fun p : plane => p 0) h
  simp [slB, slC] at h0

theorem nodup_slantTriVerts : List.Nodup slantTriVerts := by
  unfold slantTriVerts
  simp [List.nodup_cons, slA_ne_slB, slA_ne_slC, slB_ne_slC]

theorem noZero_slantTriVerts : ∀ e ∈ cyclicEdges slantTriVerts, e.1 ≠ e.2 := by
  intro e he
  simp only [slantTriVerts, cyclicEdges, cyclicEdgesAux, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact slA_ne_slB
  · exact slB_ne_slC
  · exact slA_ne_slC.symm

theorem mem_seg_AB_imp (p : plane) (hp : p ∈ segment ℝ slA slB) :
    p 0 - 3 * p 1 = 0 ∧ 2 * p 0 - p 1 ≤ 5 ∧ 0 ≤ 3 * p 0 - 4 * p 1 := by
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hp
  have e0 : p 0 = 3 * b := by rw [← heq]; simp [slA, slB]; ring
  have e1 : p 1 = b := by rw [← heq]; simp [slA, slB]
  have hb1 : b ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, e1]; ring
  · rw [e0, e1]; linarith
  · rw [e0, e1]; linarith

theorem mem_seg_BC_imp (p : plane) (hp : p ∈ segment ℝ slB slC) :
    p 0 - 3 * p 1 ≤ 0 ∧ 2 * p 0 - p 1 = 5 ∧ 0 ≤ 3 * p 0 - 4 * p 1 := by
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hp
  have e0 : p 0 = 3 * a + 4 * b := by rw [← heq]; simp [slB, slC]; ring
  have e1 : p 1 = a + 3 * b := by rw [← heq]; simp [slB, slC]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, e1]; linarith
  · rw [e0, e1]; linarith
  · rw [e0, e1]; linarith

theorem mem_seg_CA_imp (p : plane) (hp : p ∈ segment ℝ slC slA) :
    p 0 - 3 * p 1 ≤ 0 ∧ 2 * p 0 - p 1 ≤ 5 ∧ 3 * p 0 - 4 * p 1 = 0 := by
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hp
  have e0 : p 0 = 4 * a := by rw [← heq]; simp [slC, slA]; ring
  have e1 : p 1 = 3 * a := by rw [← heq]; simp [slC, slA]; ring
  have ha1 : a ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, e1]; linarith
  · rw [e0, e1]; linarith
  · rw [e0, e1]; ring

theorem seg_inter_AB_BC :
    segment ℝ slA slB ∩ segment ℝ slB slC = {slB} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · exact ⟨right_mem_segment ℝ slA slB, left_mem_segment ℝ slB slC⟩
  · intro x hx
    obtain ⟨hxAB, hxBC⟩ := hx
    have hAB := mem_seg_AB_imp x hxAB
    have hBC := mem_seg_BC_imp x hxBC
    have hx0 : x 0 = 3 := by linarith [hAB.1, hBC.2.1]
    have hx1 : x 1 = 1 := by linarith [hAB.1, hBC.2.1]
    ext i
    fin_cases i
    · simp [slB, hx0]
    · simp [slB, hx1]

theorem seg_inter_AB_CA :
    segment ℝ slA slB ∩ segment ℝ slC slA = {slA} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · exact ⟨left_mem_segment ℝ slA slB, right_mem_segment ℝ slC slA⟩
  · intro x hx
    obtain ⟨hxAB, hxCA⟩ := hx
    have hAB := mem_seg_AB_imp x hxAB
    have hCA := mem_seg_CA_imp x hxCA
    have hx0 : x 0 = 0 := by linarith [hAB.1, hCA.2.2]
    have hx1 : x 1 = 0 := by linarith [hAB.1, hCA.2.2]
    ext i
    fin_cases i
    · simp [slA, hx0]
    · simp [slA, hx1]

theorem seg_inter_BC_CA :
    segment ℝ slB slC ∩ segment ℝ slC slA = {slC} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · exact ⟨right_mem_segment ℝ slB slC, left_mem_segment ℝ slC slA⟩
  · intro x hx
    obtain ⟨hxBC, hxCA⟩ := hx
    have hBC := mem_seg_BC_imp x hxBC
    have hCA := mem_seg_CA_imp x hxCA
    have hx0 : x 0 = 4 := by linarith [hBC.2.1, hCA.2.2]
    have hx1 : x 1 = 3 := by linarith [hBC.2.1, hCA.2.2]
    ext i
    fin_cases i
    · simp [slC, hx0]
    · simp [slC, hx1]

theorem edges_slantTriVerts :
    cyclicEdges slantTriVerts = [(slA, slB), (slB, slC), (slC, slA)] := by
  simp [slantTriVerts, cyclicEdges, cyclicEdgesAux]

theorem edges_len_slantTriVerts : (cyclicEdges slantTriVerts).length = 3 := by
  simp [edges_slantTriVerts]

theorem simple_slantTriVerts : PolySimple slantTriVerts := by
  refine ⟨len_ge_slantTriVerts, nodup_slantTriVerts, noZero_slantTriVerts, ?_⟩
  intro i j hi hj hne
  have hi3 : i < 3 := by simpa [edges_len_slantTriVerts] using hi
  have hj3 : j < 3 := by simpa [edges_len_slantTriVerts] using hj
  interval_cases i <;> interval_cases j <;> simp at hne
  · constructor
    · intro _
      refine ⟨slB, by simp [edgeOcc, edges_slantTriVerts], ?_⟩
      show segment ℝ slA slB ∩ segment ℝ slB slC = {slB}
      exact seg_inter_AB_BC
    · intro hcon
      simp [edges_len_slantTriVerts, edgeAdjacent] at hcon
  · constructor
    · intro _
      refine ⟨slA, by simp [edgeOcc, edges_slantTriVerts], ?_⟩
      show segment ℝ slA slB ∩ segment ℝ slC slA = {slA}
      exact seg_inter_AB_CA
    · intro hcon
      simp [edges_len_slantTriVerts, edgeAdjacent] at hcon
  · constructor
    · intro _
      refine ⟨slB, by simp [edgeOcc, edges_slantTriVerts], ?_⟩
      show segment ℝ slB slC ∩ segment ℝ slA slB = {slB}
      rw [Set.inter_comm]
      exact seg_inter_AB_BC
    · intro hcon
      simp [edges_len_slantTriVerts, edgeAdjacent] at hcon
  · constructor
    · intro _
      refine ⟨slC, by simp [edgeOcc, edges_slantTriVerts], ?_⟩
      show segment ℝ slB slC ∩ segment ℝ slC slA = {slC}
      exact seg_inter_BC_CA
    · intro hcon
      simp [edges_len_slantTriVerts, edgeAdjacent] at hcon
  · constructor
    · intro _
      refine ⟨slA, by simp [edgeOcc, edges_slantTriVerts], ?_⟩
      show segment ℝ slC slA ∩ segment ℝ slA slB = {slA}
      rw [Set.inter_comm]
      exact seg_inter_AB_CA
    · intro hcon
      simp [edges_len_slantTriVerts, edgeAdjacent] at hcon
  · constructor
    · intro _
      refine ⟨slC, by simp [edgeOcc, edges_slantTriVerts], ?_⟩
      show segment ℝ slC slA ∩ segment ℝ slB slC = {slC}
      rw [Set.inter_comm]
      exact seg_inter_BC_CA
    · intro hcon
      simp [edges_len_slantTriVerts, edgeAdjacent] at hcon

theorem not_interior_of_eq_H1 (p : plane) (heq : p 0 - 3 * p 1 = 0)
    (hp : p ∈ interior slantTriRegion) : False := by
  rw [mem_interior_iff_mem_nhds] at hp
  have hg : Continuous fun t : ℝ => p + t • !₂[1, 0] := by fun_prop
  have h0 : (fun t : ℝ => p + t • !₂[1, 0]) 0 = p := by simp
  have hp0 : slantTriRegion ∈ nhds ((fun t : ℝ => p + t • !₂[1, 0]) 0) := by
    simpa [h0] using hp
  have hpre := hg.continuousAt.preimage_mem_nhds hp0
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨ε, hεpos, hball⟩ := hpre
  have htball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hmem2 : p + (ε / 2) • !₂[1, 0] ∈ slantTriRegion := hball htball
  have hle := hmem2.1
  have hf1 : ∀ t : ℝ, (p + t • !₂[1, 0] : plane) 0 - 3 * (p + t • !₂[1, 0] : plane) 1
      = (p 0 - 3 * p 1) + t := by
    intro t
    simp
    ring
  rw [hf1] at hle
  rw [heq] at hle
  linarith

theorem not_interior_of_eq_H2 (p : plane) (heq : 2 * p 0 - p 1 = 5)
    (hp : p ∈ interior slantTriRegion) : False := by
  rw [mem_interior_iff_mem_nhds] at hp
  have hg : Continuous fun t : ℝ => p + t • !₂[0, -1] := by fun_prop
  have h0 : (fun t : ℝ => p + t • !₂[0, -1]) 0 = p := by simp
  have hp0 : slantTriRegion ∈ nhds ((fun t : ℝ => p + t • !₂[0, -1]) 0) := by
    simpa [h0] using hp
  have hpre := hg.continuousAt.preimage_mem_nhds hp0
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨ε, hεpos, hball⟩ := hpre
  have htball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hmem2 : p + (ε / 2) • !₂[0, -1] ∈ slantTriRegion := hball htball
  have hle := hmem2.2.1
  have hf2 : ∀ t : ℝ, 2 * (p + t • !₂[0, -1] : plane) 0 - (p + t • !₂[0, -1] : plane) 1
      = (2 * p 0 - p 1) + t := by
    intro t
    simp
    ring
  rw [hf2] at hle
  rw [heq] at hle
  linarith

theorem not_interior_of_eq_H3 (p : plane) (heq : 3 * p 0 - 4 * p 1 = 0)
    (hp : p ∈ interior slantTriRegion) : False := by
  rw [mem_interior_iff_mem_nhds] at hp
  have hg : Continuous fun t : ℝ => p + t • !₂[0, 1] := by fun_prop
  have h0 : (fun t : ℝ => p + t • !₂[0, 1]) 0 = p := by simp
  have hp0 : slantTriRegion ∈ nhds ((fun t : ℝ => p + t • !₂[0, 1]) 0) := by
    simpa [h0] using hp
  have hpre := hg.continuousAt.preimage_mem_nhds hp0
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨ε, hεpos, hball⟩ := hpre
  have htball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hmem2 : p + (ε / 2) • !₂[0, 1] ∈ slantTriRegion := hball htball
  have hle := hmem2.2.2
  have hf3 : ∀ t : ℝ, 3 * (p + t • !₂[0, 1] : plane) 0 - 4 * (p + t • !₂[0, 1] : plane) 1
      = (3 * p 0 - 4 * p 1) - 4 * t := by
    intro t
    simp
    ring
  rw [hf3] at hle
  rw [heq] at hle
  linarith

theorem frontier_interior_eq : interior slantTriRegion = slantTriInterior := by
  apply Set.Subset.antisymm
  · intro p hp
    have hmem : p ∈ slantTriRegion := interior_subset hp
    have g1 : p 0 - 3 * p 1 < 0 :=
      lt_of_le_of_ne hmem.1 (fun heq => not_interior_of_eq_H1 p heq hp)
    have g2 : 2 * p 0 - p 1 < 5 :=
      lt_of_le_of_ne hmem.2.1 (fun heq => not_interior_of_eq_H2 p heq hp)
    have g3 : 0 < 3 * p 0 - 4 * p 1 :=
      lt_of_le_of_ne hmem.2.2 (fun heq => not_interior_of_eq_H3 p heq.symm hp)
    exact ⟨g1, g2, g3⟩
  · exact interior_maximal slantTriInterior_subset_region isOpen_slantTriInterior

theorem frontier_seg_AB (p : plane) : p ∈ segment ℝ slA slB ↔
    p 0 - 3 * p 1 = 0 ∧ 2 * p 0 - p 1 ≤ 5 ∧ 0 ≤ 3 * p 0 - 4 * p 1 := by
  constructor
  · exact mem_seg_AB_imp p
  · intro hp
    obtain ⟨g1, g2, g3⟩ := hp
    have hb0 : 0 ≤ p 1 := by linarith
    have hb1 : p 1 ≤ 1 := by linarith
    refine ⟨1 - p 1, p 1, by linarith, hb0, by ring, ?_⟩
    ext i
    fin_cases i
    · show ((1 - p 1) • slA + p 1 • slB) 0 = p 0
      simp [slA, slB]
      linarith
    · show ((1 - p 1) • slA + p 1 • slB) 1 = p 1
      simp [slA, slB]

theorem frontier_seg_BC (p : plane) : p ∈ segment ℝ slB slC ↔
    p 0 - 3 * p 1 ≤ 0 ∧ 2 * p 0 - p 1 = 5 ∧ 0 ≤ 3 * p 0 - 4 * p 1 := by
  constructor
  · exact mem_seg_BC_imp p
  · intro hp
    obtain ⟨g1, g2, g3⟩ := hp
    refine ⟨(3 * p 0 - 4 * p 1) / 5, (-p 0 + 3 * p 1) / 5, by linarith,
      by linarith, by linarith, ?_⟩
    ext i
    fin_cases i
    · show (((3 * p 0 - 4 * p 1) / 5) • slB
          + (((-p 0 + 3 * p 1) / 5)) • slC) 0 = p 0
      simp [slB, slC]
      linarith
    · show (((3 * p 0 - 4 * p 1) / 5) • slB
          + (((-p 0 + 3 * p 1) / 5)) • slC) 1 = p 1
      simp [slB, slC]
      linarith

theorem frontier_seg_CA (p : plane) : p ∈ segment ℝ slC slA ↔
    p 0 - 3 * p 1 ≤ 0 ∧ 2 * p 0 - p 1 ≤ 5 ∧ 3 * p 0 - 4 * p 1 = 0 := by
  constructor
  · exact mem_seg_CA_imp p
  · intro hp
    obtain ⟨g1, g2, g3⟩ := hp
    have ha0 : 0 ≤ p 0 / 4 := by linarith
    have hb0 : 0 ≤ 1 - p 0 / 4 := by linarith
    refine ⟨p 0 / 4, 1 - p 0 / 4, ha0, hb0, by ring, ?_⟩
    ext i
    fin_cases i
    · show ((p 0 / 4) • slC + (1 - p 0 / 4) • slA) 0 = p 0
      simp [slC, slA]
    · show ((p 0 / 4) • slC + (1 - p 0 / 4) • slA) 1 = p 1
      simp [slC, slA]
      linarith

theorem frontier_slantTriRegion :
    frontier slantTriRegion = boundarySet slantTriVerts := by
  have hclosed : closure slantTriRegion = slantTriRegion :=
    isClosed_slantTriRegion.closure_eq
  rw [← closure_sdiff_interior, hclosed, frontier_interior_eq]
  ext p
  rw [Set.mem_sdiff]
  constructor
  · intro hp
    obtain ⟨⟨h1, h2, h3⟩, hn⟩ := hp
    rcases lt_or_eq_of_le h1 with hlt1 | heq1
    · rcases lt_or_eq_of_le h2 with hlt2 | heq2
      · rcases lt_or_eq_of_le h3 with hlt3 | heq3
        · exact (hn ⟨hlt1, hlt2, hlt3⟩).elim
        · exact ⟨(slC, slA), by simp [edges_slantTriVerts],
            (frontier_seg_CA p).mpr ⟨h1, h2, heq3.symm⟩⟩
      · exact ⟨(slB, slC), by simp [edges_slantTriVerts],
          (frontier_seg_BC p).mpr ⟨h1, heq2, h3⟩⟩
    · exact ⟨(slA, slB), by simp [edges_slantTriVerts],
        (frontier_seg_AB p).mpr ⟨heq1, h2, h3⟩⟩
  · intro hp
    obtain ⟨e, he, hmem⟩ := hp
    simp only [edges_slantTriVerts, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl
    · have h := (frontier_seg_AB p).mp hmem
      obtain ⟨e1, e2, e3⟩ := h
      refine ⟨⟨le_of_eq e1, e2, e3⟩, ?_⟩
      intro hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      linarith
    · have h := (frontier_seg_BC p).mp hmem
      obtain ⟨e1, e2, e3⟩ := h
      refine ⟨⟨e1, le_of_eq e2, e3⟩, ?_⟩
      intro hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      linarith
    · have h := (frontier_seg_CA p).mp hmem
      obtain ⟨e1, e2, e3⟩ := h
      refine ⟨⟨e1, e2, le_of_eq e3.symm⟩, ?_⟩
      intro hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      linarith

theorem generalPositionOf_slantTriVerts : generalPositionOf slantTriVerts := by
  have hA : slA 0 = (0 : ℝ) := by simp [slA]
  have hB : slB 0 = (3 : ℝ) := by simp [slB]
  have hC : slC 0 = (4 : ℝ) := by simp [slC]
  show ([slA 0, slB 0, slC 0]).Pairwise (· ≠ ·)
  rw [hA, hB, hC]
  apply List.Pairwise.cons
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> norm_num
  · apply List.Pairwise.cons
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      norm_num
    · apply List.Pairwise.cons
      · intro y hy
        simp at hy
      · exact List.Pairwise.nil

def slantTriPoly : Poly :=
  { vertices := slantTriVerts
    region := slantTriRegion
    boundary_eq := frontier_slantTriRegion
    closed_region := isClosed_slantTriRegion
    bounded := isBounded_slantTriRegion
    interior_nonempty := interiorNonempty_slantTriRegion
    simple := simple_slantTriVerts }
def slantTriWorkspace : Workspace :=
  { outer := slantTriPoly
    holes := []
    hole_inside := by simp
    holes_disjoint := List.Pairwise.nil }

theorem generalPosition_slantTriWorkspace :
    slantTriWorkspace.GeneralPosition := by
  unfold Workspace.GeneralPosition
  rw [slantTriWorkspace.allVertices_of_holes_nil rfl]
  exact generalPositionOf_slantTriVerts

theorem vertexCount_slantTriWorkspace : slantTriWorkspace.vertexCount = 3 := by
  rw [slantTriWorkspace.vertexCount_of_holes_nil rfl]
  rfl

/-- Free space of the slanted-triangle workspace is its interior. -/
theorem freeSpace_slantTriWorkspace :
    slantTriWorkspace.freeSpace = slantTriInterior := by
  have hH : holeUnion slantTriWorkspace.holes = ∅ := rfl
  unfold Workspace.freeSpace
  rw [hH, Set.sdiff_empty]
  exact frontier_interior_eq

/-- Coordinate test for free-space membership. -/
theorem mem_freeSpace_iff (p : plane) :
    p ∈ slantTriWorkspace.freeSpace ↔
      p 0 - 3 * p 1 < 0 ∧ 2 * p 0 - p 1 < 5 ∧ 0 < 3 * p 0 - 4 * p 1 := by
  rw [freeSpace_slantTriWorkspace]
  exact Iff.rfl

/-- The upward ray from the middle vertex starts in free space. -/
theorem upFree_slB : UpFree slantTriWorkspace slB := by
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  refine ⟨1, by norm_num, fun y hy1 hy2 => ?_⟩
  rw [hs1] at hy1 hy2
  rw [mem_freeSpace_iff]
  have hp0 : ((!₂[slB 0, y] : plane) 0) = 3 := by simp [hs0]
  have hp1 : ((!₂[slB 0, y] : plane) 1) = y := by simp
  rw [hp0, hp1]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The downward ray from the middle vertex exits at once. -/
theorem not_downFree_slB : ¬ DownFree slantTriWorkspace slB := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  have h1 : slB 1 - ε < 1 - ε / 2 := by rw [hs1]; linarith
  have h2 : (1:ℝ) - ε / 2 < slB 1 := by rw [hs1]; linarith
  have hmem' := hmem (1 - ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slB 0, 1 - ε / 2] : plane) 0) = 3 := by simp [hs0]
  have hp1 : ((!₂[slB 0, 1 - ε / 2] : plane) 1) = 1 - ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨hA, -, -⟩ := hmem'
  linarith

/-- The upward ray from the lowest vertex exits at once. -/
theorem not_upFree_slA : ¬ UpFree slantTriWorkspace slA := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slA 0 = 0 := by simp [slA]
  have hs1 : slA 1 = 0 := by simp [slA]
  have h1 : slA 1 < ε / 2 := by rw [hs1]; linarith
  have h2 : ε / 2 < slA 1 + ε := by rw [hs1]; linarith
  have hmem' := hmem (ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slA 0, ε / 2] : plane) 0) = 0 := by simp [hs0]
  have hp1 : ((!₂[slA 0, ε / 2] : plane) 1) = ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, -, hC⟩ := hmem'
  linarith

/-- The downward ray from the lowest vertex exits at once. -/
theorem not_downFree_slA : ¬ DownFree slantTriWorkspace slA := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slA 0 = 0 := by simp [slA]
  have hs1 : slA 1 = 0 := by simp [slA]
  have h1 : slA 1 - ε < -ε / 2 := by rw [hs1]; linarith
  have h2 : (-ε / 2) < slA 1 := by rw [hs1]; linarith
  have hmem' := hmem (-ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slA 0, -ε / 2] : plane) 0) = 0 := by simp [hs0]
  have hp1 : ((!₂[slA 0, -ε / 2] : plane) 1) = -ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨hA, -, -⟩ := hmem'
  linarith

/-- The upward ray from the top vertex exits at once. -/
theorem not_upFree_slC : ¬ UpFree slantTriWorkspace slC := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slC 0 = 4 := by simp [slC]
  have hs1 : slC 1 = 3 := by simp [slC]
  have h1 : slC 1 < 3 + ε / 2 := by rw [hs1]; linarith
  have h2 : 3 + ε / 2 < slC 1 + ε := by rw [hs1]; linarith
  have hmem' := hmem (3 + ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slC 0, 3 + ε / 2] : plane) 0) = 4 := by simp [hs0]
  have hp1 : ((!₂[slC 0, 3 + ε / 2] : plane) 1) = 3 + ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, -, hC⟩ := hmem'
  linarith

/-- The downward ray from the top vertex exits at once. -/
theorem not_downFree_slC : ¬ DownFree slantTriWorkspace slC := by
  rintro ⟨ε, hε, hmem⟩
  have hs0 : slC 0 = 4 := by simp [slC]
  have hs1 : slC 1 = 3 := by simp [slC]
  have h1 : slC 1 - ε < 3 - ε / 2 := by rw [hs1]; linarith
  have h2 : (3:ℝ) - ε / 2 < slC 1 := by rw [hs1]; linarith
  have hmem' := hmem (3 - ε / 2) h1 h2
  rw [mem_freeSpace_iff] at hmem'
  have hp0 : ((!₂[slC 0, 3 - ε / 2] : plane) 0) = 4 := by simp [hs0]
  have hp1 : ((!₂[slC 0, 3 - ε / 2] : plane) 1) = 3 - ε / 2 := by simp
  rw [hp0, hp1] at hmem'
  obtain ⟨-, hB, -⟩ := hmem'
  linarith

/-- The up wall at the middle vertex spans `1 < y < 9/4`. -/
theorem isUpExt_slB :
    IsUpExt slantTriWorkspace slB ⟨3, 1, 9 / 4, by norm_num⟩ := by
  have hs0 : slB 0 = 3 := by simp [slB]
  have hs1 : slB 1 = 1 := by simp [slB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3:ℝ) = slB 0
    rw [hs0]
  · show (1:ℝ) = slB 1
    rw [hs1]
  · intro p hp
    obtain ⟨hx, hlo, hhi⟩ := hp
    have hx3 : p 0 = 3 := hx
    have hlo1 : (1:ℝ) < p 1 := hlo
    have hhi9 : p 1 < 9 / 4 := hhi
    rw [mem_freeSpace_iff]
    refine ⟨by linarith, by linarith, by linarith⟩
  · show (!₂[slB 0, 9 / 4] : plane) ∉ slantTriWorkspace.freeSpace
    intro hcon
    rw [mem_freeSpace_iff] at hcon
    have hp0 : ((!₂[slB 0, 9 / 4] : plane) 0) = 3 := by simp [hs0]
    have hp1 : ((!₂[slB 0, 9 / 4] : plane) 1) = 9 / 4 := by simp
    rw [hp0, hp1] at hcon
    obtain ⟨-, -, hC⟩ := hcon
    norm_num at hC

/-- The lowest vertex emits no walls. -/
theorem vertexWalls_slA : vertexWalls slantTriWorkspace slA = [] := by
  classical
  unfold vertexWalls
  rw [dite_eq_right not_upFree_slA, dite_eq_right not_downFree_slA, List.append_nil]

/-- The top vertex emits no walls. -/
theorem vertexWalls_slC : vertexWalls slantTriWorkspace slC = [] := by
  classical
  unfold vertexWalls
  rw [dite_eq_right not_upFree_slC, dite_eq_right not_downFree_slC, List.append_nil]

/-- The middle vertex emits exactly its up wall. -/
theorem vertexWalls_slB :
    vertexWalls slantTriWorkspace slB = [⟨3, 1, 9 / 4, by norm_num⟩] := by
  classical
  have hEq : upExt slantTriWorkspace slB upFree_slB = ⟨3, 1, 9 / 4, by norm_num⟩ :=
    IsUpExt.unique (isUpExt_upExt _) isUpExt_slB
  unfold vertexWalls
  rw [dite_eq_left upFree_slB, dite_eq_right not_downFree_slB]
  show [upExt slantTriWorkspace slB upFree_slB] ++ [] = _
  rw [hEq, List.append_nil]

/-- The workspace has exactly one wall. -/
theorem wallList_slantTriWorkspace :
    wallList slantTriWorkspace = [⟨3, 1, 9 / 4, by norm_num⟩] := by
  have hAV : slantTriWorkspace.allVertices = [slA, slB, slC] := rfl
  unfold wallList
  rw [hAV]
  simp only [List.flatMap_cons, List.flatMap_nil, vertexWalls_slA, vertexWalls_slB,
    vertexWalls_slC, List.nil_append, List.append_nil]

#print axioms freeSpace_slantTriWorkspace
#print axioms upFree_slB
#print axioms not_downFree_slB
#print axioms not_upFree_slA
#print axioms not_downFree_slA
#print axioms not_upFree_slC
#print axioms not_downFree_slC
#print axioms isUpExt_slB
#print axioms vertexWalls_slA
#print axioms vertexWalls_slC
#print axioms vertexWalls_slB
#print axioms wallList_slantTriWorkspace

end Cslib.Planning.MotionPlanning.VerticalDecompositionWallsTests
