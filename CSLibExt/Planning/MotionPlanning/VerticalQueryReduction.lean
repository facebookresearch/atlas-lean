/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionCells
public import CSLibExt.Planning.MotionPlanning.VerticalCellsConnectivity

/-!
# Whole-plane query reduction to a bounded workspace

The construction has two parts. This stage builds the parameterized
outer triangle: for `0 < S`, `0 < δ`, and `δ < S`, the polygon
`outerTriPoly S δ` has three vertices with pairwise distinct
x-coordinates, its region is an explicit intersection of three
half-planes, and the quarter box `[-S/4, S/4]²` lies in its interior.
The offset `δ` separates the two left vertex x-coordinates. A later
stage chooses `S` and `δ` from finitely many polygonal obstacles and
two query points, so that whole-plane path-connectivity queries reduce
to the bounded workspace with this outer polygon (LaValle, Planning
Algorithms, Sec. 6.2.2: the bounded workspace is chosen per query pair).
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning.PolygonalWorkspace

open Set
open VerticalCells

/-- Bottom-left vertex of the outer triangle at scale `S` with offset `δ`. -/
def triA (S δ : ℝ) : plane := !₂[-3 * S - 2 * δ, -2 * S]

/-- Bottom-right vertex of the outer triangle at scale `S`. -/
def triC (S : ℝ) : plane := !₂[3 * S, -2 * S]

/-- Apex vertex of the outer triangle at scale `S` with offset `δ`. -/
def triD (S δ : ℝ) : plane := !₂[-3 * S - δ, 4 * S]

/-- DEFINITIONAL: the closed outer triangle as an intersection of three
closed half-planes: above the bottom edge, left of the right edge, and
right of the left edge. -/
def outerTriRegion (S δ : ℝ) : Set plane :=
  {p | -2 * S ≤ p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ}

/-- DEFINITIONAL: the open outer triangle via strict inequalities. -/
def outerTriInterior (S δ : ℝ) : Set plane :=
  {p | -2 * S < p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ}

/-- DEFINITIONAL computation: x-coordinate of the bottom-left vertex. -/
theorem triA_x (S δ : ℝ) : (triA S δ) 0 = -3 * S - 2 * δ := by simp [triA]

/-- DEFINITIONAL computation: y-coordinate of the bottom-left vertex. -/
theorem triA_y (S δ : ℝ) : (triA S δ) 1 = -2 * S := by simp [triA]

/-- DEFINITIONAL computation: x-coordinate of the bottom-right vertex. -/
theorem triC_x (S : ℝ) : (triC S) 0 = 3 * S := by simp [triC]

/-- DEFINITIONAL computation: y-coordinate of the bottom-right vertex. -/
theorem triC_y (S : ℝ) : (triC S) 1 = -2 * S := by simp [triC]

/-- DEFINITIONAL computation: x-coordinate of the apex vertex. -/
theorem triD_x (S δ : ℝ) : (triD S δ) 0 = -3 * S - δ := by simp [triD]

/-- DEFINITIONAL computation: y-coordinate of the apex vertex. -/
theorem triD_y (S δ : ℝ) : (triD S δ) 1 = 4 * S := by simp [triD]

/-- The bottom vertices differ (x-coordinates differ). -/
theorem triA_ne_triC (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    triA S δ ≠ triC S := by
  intro h
  have hx := congrArg (fun q : plane => q 0) h
  rw [triA_x, triC_x] at hx
  linarith

/-- The bottom-left vertex differs from the apex (x-coordinates differ). -/
theorem triA_ne_triD (S δ : ℝ) (hδ : 0 < δ) :
    triA S δ ≠ triD S δ := by
  intro h
  have hx := congrArg (fun q : plane => q 0) h
  rw [triA_x, triD_x] at hx
  linarith

/-- The bottom-right vertex differs from the apex (y-coordinates differ). -/
theorem triC_ne_triD (S δ : ℝ) (hS : 0 < S) :
    triC S ≠ triD S δ := by
  intro h
  have hx := congrArg (fun q : plane => q 1) h
  rw [triC_y, triD_y] at hx
  linarith

/-- The explicit outer-triangle region is closed. -/
theorem isClosed_outerTriRegion (S δ : ℝ) : IsClosed (outerTriRegion S δ) := by
  have cf1 : Continuous fun p : plane => p 1 := by fun_prop
  have cg1 : Continuous fun _ : plane => (-2 * S : ℝ) := continuous_const
  have h1 : IsClosed {p : plane | -2 * S ≤ p 1} := isClosed_le cg1 cf1
  have cf2 : Continuous fun p : plane => 6 * S * p 0 + (6 * S + δ) * p 1 := by
    fun_prop
  have cg2 : Continuous fun _ : plane => (6 * S ^ 2 - 2 * S * δ : ℝ) :=
    continuous_const
  have h2 : IsClosed {p : plane |
      6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ} :=
    isClosed_le cf2 cg2
  have cf3 : Continuous fun p : plane => -6 * S * p 0 + δ * p 1 := by fun_prop
  have cg3 : Continuous fun _ : plane => (18 * S ^ 2 + 10 * S * δ : ℝ) :=
    continuous_const
  have h3 : IsClosed {p : plane |
      -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ} :=
    isClosed_le cf3 cg3
  have hsub : outerTriRegion S δ =
      {p : plane | -2 * S ≤ p 1} ∩
        ({p : plane |
          6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ} ∩
        {p : plane | -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ}) :=
    rfl
  rw [hsub]
  exact IsClosed.inter h1 (IsClosed.inter h2 h3)

/-- The explicit outer-triangle region is bounded. -/
theorem isBounded_outerTriRegion (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    Bornology.IsBounded (outerTriRegion S δ) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨5 * S + 2 * δ, fun p hp => ?_⟩
  obtain ⟨hc1, hc2, hc3⟩ := hp
  have hS6 : (0:ℝ) < 6 * S := by linarith
  have hpos : (0:ℝ) < 6 * S + 2 * δ := by linarith
  have hsum : (6 * S + 2 * δ) * p 1 ≤ (6 * S + 2 * δ) * (4 * S) := by
    linarith [hc2, hc3]
  have h1hi : p 1 ≤ 4 * S := le_of_mul_le_mul_left hsum hpos
  have hSd : (0:ℝ) ≤ (6 * S + δ) * (p 1 + 2 * S) :=
    mul_nonneg (by linarith) (by linarith)
  have h2' : (6 * S) * p 0 ≤ (6 * S) * (3 * S) := by linarith [hc2, hSd]
  have h0hi : p 0 ≤ 3 * S := le_of_mul_le_mul_left h2' hS6
  have hSd2 : (0:ℝ) ≤ δ * (p 1 + 2 * S) :=
    mul_nonneg (le_of_lt hδ) (by linarith)
  have h3' : (6 * S) * (-3 * S - 2 * δ) ≤ (6 * S) * p 0 := by
    linarith [hc3, hSd2]
  have h0lo : -3 * S - 2 * δ ≤ p 0 := le_of_mul_le_mul_left h3' hS6
  have g0 : p.ofLp 0 = p 0 := rfl
  have g1 : p.ofLp 1 = p 1 := rfl
  have hsq : ‖p‖ ^ 2 ≤ (5 * S + 2 * δ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, g0, g1]
    have hnn : (0:ℝ) ≤ ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 := by positivity
    rw [Real.sq_sqrt hnn]
    simp only [Real.norm_eq_abs, sq_abs]
    have hint0 : (0:ℝ) ≤ (3 * S + 2 * δ - p 0) * (3 * S + 2 * δ + p 0) :=
      mul_nonneg (by linarith) (by linarith)
    have hint1 : (0:ℝ) ≤ (4 * S - p 1) * (4 * S + p 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hSδ : (0:ℝ) ≤ S * δ := le_of_lt (mul_pos hS hδ)
    nlinarith [hint0, hint1, hSδ]
  nlinarith [hsq, norm_nonneg p, show (0:ℝ) ≤ ‖p‖ + (5 * S + 2 * δ) by positivity]

/-- The open outer triangle is open. -/
theorem isOpen_outerTriInterior (S δ : ℝ) : IsOpen (outerTriInterior S δ) := by
  have cf1 : Continuous fun p : plane => p 1 := by fun_prop
  have cg1 : Continuous fun _ : plane => (-2 * S : ℝ) := continuous_const
  have h1 : IsOpen {p : plane | -2 * S < p 1} := isOpen_lt cg1 cf1
  have cf2 : Continuous fun p : plane => 6 * S * p 0 + (6 * S + δ) * p 1 := by
    fun_prop
  have cg2 : Continuous fun _ : plane => (6 * S ^ 2 - 2 * S * δ : ℝ) :=
    continuous_const
  have h2 : IsOpen {p : plane |
      6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ} :=
    isOpen_lt cf2 cg2
  have cf3 : Continuous fun p : plane => -6 * S * p 0 + δ * p 1 := by fun_prop
  have cg3 : Continuous fun _ : plane => (18 * S ^ 2 + 10 * S * δ : ℝ) :=
    continuous_const
  have h3 : IsOpen {p : plane |
      -6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ} :=
    isOpen_lt cf3 cg3
  have hsub : outerTriInterior S δ =
      {p : plane | -2 * S < p 1} ∩
        ({p : plane |
          6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ} ∩
        {p : plane | -6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ}) :=
    rfl
  rw [hsub]
  exact IsOpen.inter h1 (IsOpen.inter h2 h3)

/-- The open outer triangle lies inside the closed region. -/
theorem outerTriInterior_subset_region (S δ : ℝ) :
    outerTriInterior S δ ⊆ outerTriRegion S δ := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩

/-- The origin lies strictly inside the outer triangle. -/
theorem zero_mem_outerTriInterior (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (hδS : δ < S) : !₂[0, 0] ∈ outerTriInterior S δ := by
  have c0 : (!₂[0, 0] : plane) 0 = 0 := by simp
  have c1 : (!₂[0, 0] : plane) 1 = 0 := by simp
  show -2 * S < (!₂[0, 0] : plane) 1 ∧
    6 * S * (!₂[0, 0] : plane) 0 + (6 * S + δ) * (!₂[0, 0] : plane) 1 <
      6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * (!₂[0, 0] : plane) 0 + δ * (!₂[0, 0] : plane) 1 <
      18 * S ^ 2 + 10 * S * δ
  rw [c0, c1]
  refine ⟨by linarith, ?_, ?_⟩
  · have h3 : (0:ℝ) < 3 * S - δ := by linarith
    have hpos := mul_pos hS h3
    linarith [hpos]
  · have hpos2 : (0:ℝ) < 18 * S ^ 2 + 10 * S * δ := by positivity
    linarith [hpos2]

/-- The explicit outer-triangle region has nonempty interior. -/
theorem interiorNonempty_outerTriRegion (S δ : ℝ) (hS : 0 < S)
    (hδ : 0 < δ) : (interior (outerTriRegion S δ)).Nonempty := by
  have hcen : (!₂[-S - δ, 0] : plane) ∈ outerTriInterior S δ := by
    have c0 : (!₂[-S - δ, 0] : plane) 0 = -S - δ := by simp
    have c1 : (!₂[-S - δ, 0] : plane) 1 = 0 := by simp
    show -2 * S < (!₂[-S - δ, 0] : plane) 1 ∧
      6 * S * (!₂[-S - δ, 0] : plane) 0 +
          (6 * S + δ) * (!₂[-S - δ, 0] : plane) 1 <
        6 * S ^ 2 - 2 * S * δ ∧
      -6 * S * (!₂[-S - δ, 0] : plane) 0 +
          δ * (!₂[-S - δ, 0] : plane) 1 <
        18 * S ^ 2 + 10 * S * δ
    rw [c0, c1]
    have hpos : (0:ℝ) < 12 * S ^ 2 + 4 * S * δ := by positivity
    exact ⟨by linarith, by linarith [hpos], by linarith [hpos]⟩
  refine ⟨!₂[-S - δ, 0], ?_⟩
  exact interior_maximal (outerTriInterior_subset_region S δ)
    (isOpen_outerTriInterior S δ) hcen

/-- Witness direction: downward unit step for the bottom edge. -/
private def outer_e_down : plane := !₂[0, -1]

/-- Witness direction: rightward unit step for the right edge. -/
private def outer_e_right : plane := !₂[1, 0]

/-- Witness direction: leftward unit step for the left edge. -/
private def outer_e_left : plane := !₂[-1, 0]

private theorem outer_e_down_norm : ‖outer_e_down‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [outer_e_down]

private theorem outer_e_right_norm : ‖outer_e_right‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [outer_e_right]

private theorem outer_e_left_norm : ‖outer_e_left‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [outer_e_left]

private theorem outer_dist_down (p : plane) (t : ℝ) :
    dist (p + t • outer_e_down) p = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, outer_e_down_norm, mul_one,
    Real.norm_eq_abs]

private theorem outer_dist_right (p : plane) (t : ℝ) :
    dist (p + t • outer_e_right) p = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, outer_e_right_norm, mul_one,
    Real.norm_eq_abs]

private theorem outer_dist_left (p : plane) (t : ℝ) :
    dist (p + t • outer_e_left) p = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, outer_e_left_norm, mul_one,
    Real.norm_eq_abs]

/-- Points on the bottom edge line are outside the interior. -/
private theorem not_mem_interior_of_bot (S δ : ℝ) (p : plane)
    (h : p 1 = -2 * S) :
    p ∉ interior (outerTriRegion S δ) := by
  intro hmem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hεpos, hεsub⟩ := hmem
  set q := p + (ε / 2) • outer_e_down with hq
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, outer_dist_down,
      abs_of_pos (by linarith : (0:ℝ) < ε / 2)]
    linarith
  have hqmem := hεsub hqball
  simp only [outerTriRegion, mem_ofPred_eq] at hqmem
  obtain ⟨h1, _h2, _h3⟩ := hqmem
  have hc1 : q 1 = p 1 + -(ε / 2) := by simp [hq, outer_e_down]
  rw [hc1] at h1
  linarith

/-- Points on the right edge line are outside the interior. -/
private theorem not_mem_interior_of_right (S δ : ℝ) (hS : 0 < S) (p : plane)
    (h : 6 * S * p 0 + (6 * S + δ) * p 1 = 6 * S ^ 2 - 2 * S * δ) :
    p ∉ interior (outerTriRegion S δ) := by
  intro hmem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hεpos, hεsub⟩ := hmem
  set q := p + (ε / 2) • outer_e_right with hq
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, outer_dist_right,
      abs_of_pos (by linarith : (0:ℝ) < ε / 2)]
    linarith
  have hqmem := hεsub hqball
  simp only [outerTriRegion, mem_ofPred_eq] at hqmem
  obtain ⟨_h1, h2, _h3⟩ := hqmem
  have hc0 : q 0 = p 0 + ε / 2 := by simp [hq, outer_e_right]
  have hc1 : q 1 = p 1 := by simp [hq, outer_e_right]
  rw [hc0, hc1] at h2
  have hSe : (0:ℝ) < S * (ε / 2) := mul_pos hS (by linarith)
  linarith [h2, h, hSe]

/-- Points on the left edge line are outside the interior. -/
private theorem not_mem_interior_of_left (S δ : ℝ) (hS : 0 < S) (p : plane)
    (h : -6 * S * p 0 + δ * p 1 = 18 * S ^ 2 + 10 * S * δ) :
    p ∉ interior (outerTriRegion S δ) := by
  intro hmem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hεpos, hεsub⟩ := hmem
  set q := p + (ε / 2) • outer_e_left with hq
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, outer_dist_left,
      abs_of_pos (by linarith : (0:ℝ) < ε / 2)]
    linarith
  have hqmem := hεsub hqball
  simp only [outerTriRegion, mem_ofPred_eq] at hqmem
  obtain ⟨_h1, _h2, h3⟩ := hqmem
  have hc0 : q 0 = p 0 + -(ε / 2) := by simp [hq, outer_e_left]
  have hc1 : q 1 = p 1 := by simp [hq, outer_e_left]
  rw [hc0, hc1] at h3
  have hSe : (0:ℝ) < S * (ε / 2) := mul_pos hS (by linarith)
  linarith [h3, h, hSe]

/-- The interior of the closed outer triangle is the strict-inequality set. -/
theorem interior_outerTriRegion_eq (S δ : ℝ) (hS : 0 < S) :
    interior (outerTriRegion S δ) = outerTriInterior S δ := by
  apply Set.eq_of_subset_of_subset
  · intro p hmem
    have hsub : p ∈ outerTriRegion S δ := interior_subset hmem
    simp only [outerTriRegion, mem_ofPred_eq] at hsub
    obtain ⟨hle1, hle2, hle3⟩ := hsub
    simp only [outerTriInterior, mem_ofPred_eq]
    have hf1 : -2 * S < p 1 := by
      by_contra hcon
      have heq : p 1 = -2 * S := by linarith
      exact not_mem_interior_of_bot S δ p heq hmem
    have hf2 : 6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ := by
      by_contra hcon
      have heq : 6 * S * p 0 + (6 * S + δ) * p 1 = 6 * S ^ 2 - 2 * S * δ := by
        linarith
      exact not_mem_interior_of_right S δ hS p heq hmem
    have hf3 : -6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ := by
      by_contra hcon
      have heq : -6 * S * p 0 + δ * p 1 = 18 * S ^ 2 + 10 * S * δ := by
        linarith
      exact not_mem_interior_of_left S δ hS p heq hmem
    exact ⟨hf1, hf2, hf3⟩
  · have hmono := interior_mono (outerTriInterior_subset_region S δ)
    rw [IsOpen.interior_eq (isOpen_outerTriInterior S δ)] at hmono
    exact hmono

/-- Adjacent outer sides through the bottom-right vertex meet only there. -/
private theorem seg_triAC_triCD_inter (S δ : ℝ) (hS : 0 < S) :
    (segment ℝ (triA S δ) (triC S) ∩ segment ℝ (triC S) (triD S δ)
      : Set plane) = {triC S} := by
  ext p
  constructor
  · rintro ⟨hAC, hCD⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hAC
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hCD
    have e0 : c * (3 * S) + d * (-3 * S - δ)
        = a * (-3 * S - 2 * δ) + b * (3 * S) :=
      congrArg (fun q : plane => q 0) heq
    have e1 : c * (-2 * S) + d * (4 * S)
        = a * (-2 * S) + b * (-2 * S) :=
      congrArg (fun q : plane => q 1) heq
    have e1' : S * (-2 * c + 4 * d) = S * (-2 * a - 2 * b) := by
      linarith [e1]
    have e1'' : -2 * c + 4 * d = -2 * a - 2 * b :=
      mul_left_cancel₀ (ne_of_gt hS) e1'
    have hd0 : d = 0 := by linarith [e1'', hab, hcd]
    have hc1 : c = 1 := by linarith [hcd, hd0]
    have e0' : (6 * S + 2 * δ) * a = 0 := by
      have hb0 : b = 1 - a := by linarith [hab]
      have e0c := e0
      rw [hc1, hd0, hb0] at e0c
      linarith [e0c]
    simp only [Set.mem_singleton_iff]
    ext i
    fin_cases i
    · show a * (-3 * S - 2 * δ) + b * (3 * S) = 3 * S
      linear_combination -e0' + 3 * S * hab
    · show a * (-2 * S) + b * (-2 * S) = -2 * S
      linear_combination -2 * S * hab
  · intro hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨right_mem_segment ℝ (triA S δ) (triC S),
      left_mem_segment ℝ (triC S) (triD S δ)⟩

/-- Adjacent outer sides through the apex meet only there. -/
private theorem seg_triCD_triDA_inter (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    (segment ℝ (triC S) (triD S δ) ∩ segment ℝ (triD S δ) (triA S δ)
      : Set plane) = {triD S δ} := by
  ext p
  constructor
  · rintro ⟨hCD, hDA⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hCD
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hDA
    have e0 : c * (-3 * S - δ) + d * (-3 * S - 2 * δ)
        = a * (3 * S) + b * (-3 * S - δ) :=
      congrArg (fun q : plane => q 0) heq
    have e1 : c * (4 * S) + d * (-2 * S)
        = a * (-2 * S) + b * (4 * S) :=
      congrArg (fun q : plane => q 1) heq
    have e1' : S * (4 * c - 2 * d + 2 * a - 4 * b) = S * 0 := by
      linarith [e1]
    have e1'' : 4 * c - 2 * d + 2 * a - 4 * b = 0 :=
      mul_left_cancel₀ (ne_of_gt hS) e1'
    have hbd : b + d = 1 := by linarith [e1'', hab, hcd]
    have ha : a = d := by linarith [hab, hbd]
    have hc : c = b := by linarith [hcd, hbd]
    rw [ha, hc] at e0
    have e0' : d * (6 * S + 2 * δ) = 0 := by linarith [e0]
    have hd0 : d = 0 := by
      have hpos : (0:ℝ) < 6 * S + 2 * δ := by linarith
      rcases mul_eq_zero.mp e0' with h | h
      · exact h
      · exact absurd h hpos.ne'
    have hb1 : b = 1 := by linarith [hbd, hd0]
    have ha0 : a = 0 := by linarith [hab, hb1]
    simp only [Set.mem_singleton_iff]
    rw [ha0, hb1]
    simp
  · intro hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨right_mem_segment ℝ (triC S) (triD S δ),
      left_mem_segment ℝ (triD S δ) (triA S δ)⟩

/-- Adjacent outer sides through the bottom-left vertex meet only there. -/
private theorem seg_triDA_triAC_inter (S δ : ℝ) (hS : 0 < S) :
    (segment ℝ (triD S δ) (triA S δ) ∩ segment ℝ (triA S δ) (triC S)
      : Set plane) = {triA S δ} := by
  ext p
  constructor
  · rintro ⟨hDA, hAC⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hDA
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hAC
    have e1 : c * (-2 * S) + d * (-2 * S)
        = a * (4 * S) + b * (-2 * S) :=
      congrArg (fun q : plane => q 1) heq
    have e1' : S * (-2 * c - 2 * d) = S * (4 * a - 2 * b) := by
      linarith [e1]
    have e1'' : -2 * c - 2 * d = 4 * a - 2 * b :=
      mul_left_cancel₀ (ne_of_gt hS) e1'
    have ha0 : a = 0 := by linarith [e1'', hab, hcd]
    have hb1 : b = 1 := by linarith [hab, ha0]
    simp only [Set.mem_singleton_iff]
    rw [ha0, hb1]
    simp
  · intro hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨right_mem_segment ℝ (triD S δ) (triA S δ),
      left_mem_segment ℝ (triA S δ) (triC S)⟩

/-- Bottom side: the segment from `triA` to `triC`, parametrized by `p 0`. -/
private theorem seg_mem_AC_iff (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (p : plane) :
    p ∈ segment ℝ (triA S δ) (triC S) ↔
    p 1 = -2 * S ∧
    6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    have h0 : (a • triA S δ + b • triC S) 0 = p 0 := by rw [h]
    have h1 : (a • triA S δ + b • triC S) 1 = p 1 := by rw [h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triA_x, triA_y,
      triC_x, triC_y] at h0 h1
    have habS : (a + b) * S = 1 * S := by rw [hab]
    have heq : p 1 = -2 * S := by linarith [h1, habS]
    have h0S := congrArg (fun x : ℝ => (6 * S) * x) h0
    have h1S := congrArg (fun x : ℝ => (6 * S + δ) * x) h1
    have habS2 : (a + b) * S ^ 2 = 1 * S ^ 2 := by rw [hab]
    have habSd : (a + b) * (S * δ) = 1 * (S * δ) := by rw [hab]
    have hpos2 : (0:ℝ) ≤ 36 * S ^ 2 + 12 * S * δ := by positivity
    have hle2 : 6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ := by
      have hprod : (0:ℝ) ≤ (36 * S ^ 2 + 12 * S * δ) * a :=
        mul_nonneg hpos2 ha
      linarith [h0S, h1S, habS2, habSd, hprod]
    have h0Sn := congrArg (fun x : ℝ => (-6 * S) * x) h0
    have h1Sd := congrArg (fun x : ℝ => δ * x) h1
    have hle3 : -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ := by
      have hprod : (0:ℝ) ≤ (36 * S ^ 2 + 12 * S * δ) * b :=
        mul_nonneg hpos2 hb
      linarith [h0Sn, h1Sd, habS2, habSd, hprod]
    exact ⟨heq, hle2, hle3⟩
  · rintro ⟨heq, hle2, hle3⟩
    have hS6 : (0:ℝ) < 6 * S := by linarith
    have hpos : (0:ℝ) < 6 * S + 2 * δ := by linarith
    have hSd : (0:ℝ) ≤ (6 * S + δ) * (p 1 + 2 * S) :=
      mul_nonneg (by linarith) (by linarith)
    have h2' : (6 * S) * p 0 ≤ (6 * S) * (3 * S) := by linarith [hle2, hSd]
    have hpx_hi : p 0 ≤ 3 * S := le_of_mul_le_mul_left h2' hS6
    have hSd2 : (0:ℝ) ≤ δ * (p 1 + 2 * S) :=
      mul_nonneg (le_of_lt hδ) (by linarith)
    have h3' : (6 * S) * (-3 * S - 2 * δ) ≤ (6 * S) * p 0 := by
      linarith [hle3, hSd2]
    have hpx_lo : -3 * S - 2 * δ ≤ p 0 := le_of_mul_le_mul_left h3' hS6
    set t : ℝ := (p 0 + 3 * S + 2 * δ) / (6 * S + 2 * δ) with ht
    have ht0 : (0:ℝ) ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hpos]
      linarith
    have htmul : t * (6 * S + 2 * δ) = p 0 + 3 * S + 2 * δ := by
      rw [ht, div_mul_cancel₀ _ hpos.ne']
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    ext i
    fin_cases i
    · show (1 - t) * (-3 * S - 2 * δ) + t * (3 * S) = p 0
      linarith [htmul]
    · show (1 - t) * (-2 * S) + t * (-2 * S) = p 1
      linarith [heq]

/-- Right side: the segment from `triC` to `triD`, parametrized by `p 1`. -/
private theorem seg_mem_CD_iff (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (p : plane) :
    p ∈ segment ℝ (triC S) (triD S δ) ↔
    -2 * S ≤ p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 = 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    have h0 : (a • triC S + b • triD S δ) 0 = p 0 := by rw [h]
    have h1 : (a • triC S + b • triD S δ) 1 = p 1 := by rw [h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triC_x, triC_y,
      triD_x, triD_y] at h0 h1
    have habS : (a + b) * S = 1 * S := by rw [hab]
    have hle1 : -2 * S ≤ p 1 := by
      have hbS : (0:ℝ) ≤ b * S := mul_nonneg hb hS.le
      linarith [h1, habS, hbS]
    have h0S := congrArg (fun x : ℝ => (6 * S) * x) h0
    have h1S := congrArg (fun x : ℝ => (6 * S + δ) * x) h1
    have habR : (a + b) * (6 * S ^ 2 - 2 * S * δ)
        = 1 * (6 * S ^ 2 - 2 * S * δ) := by rw [hab]
    have heq : 6 * S * p 0 + (6 * S + δ) * p 1 = 6 * S ^ 2 - 2 * S * δ := by
      linarith [h0S, h1S, habR]
    have h0Sn := congrArg (fun x : ℝ => (-6 * S) * x) h0
    have h1Sd := congrArg (fun x : ℝ => δ * x) h1
    have habR3 : (a + b) * (18 * S ^ 2 + 10 * S * δ)
        = 1 * (18 * S ^ 2 + 10 * S * δ) := by rw [hab]
    have hpos2 : (0:ℝ) ≤ 36 * S ^ 2 + 12 * S * δ := by positivity
    have hle3 : -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ := by
      have hprod : (0:ℝ) ≤ (36 * S ^ 2 + 12 * S * δ) * a :=
        mul_nonneg hpos2 ha
      linarith [h0Sn, h1Sd, habR3, hprod]
    exact ⟨hle1, heq, hle3⟩
  · rintro ⟨hle1, heq, hle3⟩
    have hS6 : (0:ℝ) < 6 * S := by linarith
    have hpos2 : (0:ℝ) < 6 * S + 2 * δ := by linarith
    have hsum : (6 * S + 2 * δ) * p 1 ≤ (6 * S + 2 * δ) * (4 * S) := by
      linarith [heq, hle3]
    have hp1_hi : p 1 ≤ 4 * S := le_of_mul_le_mul_left hsum hpos2
    set t : ℝ := (p 1 + 2 * S) / (6 * S) with ht
    have ht0 : (0:ℝ) ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) hS6.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hS6]
      linarith
    have htmul : t * (6 * S) = p 1 + 2 * S := by
      rw [ht, div_mul_cancel₀ _ hS6.ne']
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    ext i
    fin_cases i
    · show (1 - t) * (3 * S) + t * (-3 * S - δ) = p 0
      have htmulS := congrArg (fun x : ℝ => S * x) htmul
      have htmulD := congrArg (fun x : ℝ => δ * x) htmul
      have key : (6 * S) * ((1 - t) * (3 * S) + t * (-3 * S - δ))
          = (6 * S) * p 0 := by
        linarith [htmulS, htmulD, heq]
      have c0 := mul_left_cancel₀ (ne_of_gt hS6) key
      linarith [c0]
    · show (1 - t) * (-2 * S) + t * (4 * S) = p 1
      linarith [htmul]

/-- Left side: the segment from `triD` to `triA`, parametrized by `p 1`. -/
private theorem seg_mem_DA_iff (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (p : plane) :
    p ∈ segment ℝ (triD S δ) (triA S δ) ↔
    -2 * S ≤ p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 = 18 * S ^ 2 + 10 * S * δ := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    have h0 : (a • triD S δ + b • triA S δ) 0 = p 0 := by rw [h]
    have h1 : (a • triD S δ + b • triA S δ) 1 = p 1 := by rw [h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triD_x, triD_y,
      triA_x, triA_y] at h0 h1
    have habS : (a + b) * S = 1 * S := by rw [hab]
    have hle1 : -2 * S ≤ p 1 := by
      have haS : (0:ℝ) ≤ a * S := mul_nonneg ha hS.le
      linarith [h1, habS, haS]
    have h0S := congrArg (fun x : ℝ => (6 * S) * x) h0
    have h1S := congrArg (fun x : ℝ => (6 * S + δ) * x) h1
    have habR : (a + b) * (6 * S ^ 2 - 2 * S * δ)
        = 1 * (6 * S ^ 2 - 2 * S * δ) := by rw [hab]
    have hpos2 : (0:ℝ) ≤ 36 * S ^ 2 + 12 * S * δ := by positivity
    have hle2 : 6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ := by
      have hprod : (0:ℝ) ≤ (36 * S ^ 2 + 12 * S * δ) * b :=
        mul_nonneg hpos2 hb
      linarith [h0S, h1S, habR, hprod]
    have h0Sn := congrArg (fun x : ℝ => (-6 * S) * x) h0
    have h1Sd := congrArg (fun x : ℝ => δ * x) h1
    have habR3 : (a + b) * (18 * S ^ 2 + 10 * S * δ)
        = 1 * (18 * S ^ 2 + 10 * S * δ) := by rw [hab]
    have heq : -6 * S * p 0 + δ * p 1 = 18 * S ^ 2 + 10 * S * δ := by
      linarith [h0Sn, h1Sd, habR3]
    exact ⟨hle1, hle2, heq⟩
  · rintro ⟨hle1, hle2, heq3⟩
    have hS6 : (0:ℝ) < 6 * S := by linarith
    have hpos2 : (0:ℝ) < 6 * S + 2 * δ := by linarith
    have hsum : (6 * S + 2 * δ) * p 1 ≤ (6 * S + 2 * δ) * (4 * S) := by
      linarith [hle2, heq3]
    have hp1_hi : p 1 ≤ 4 * S := le_of_mul_le_mul_left hsum hpos2
    set t : ℝ := (p 1 + 2 * S) / (6 * S) with ht
    have ht0 : (0:ℝ) ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) hS6.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hS6]
      linarith
    have htmul : t * (6 * S) = p 1 + 2 * S := by
      rw [ht, div_mul_cancel₀ _ hS6.ne']
    refine ⟨t, 1 - t, ht0, by linarith, by ring, ?_⟩
    ext i
    fin_cases i
    · show t * (-3 * S - δ) + (1 - t) * (-3 * S - 2 * δ) = p 0
      have htmulD := congrArg (fun x : ℝ => δ * x) htmul
      have key : (6 * S) * (t * (-3 * S - δ) + (1 - t) * (-3 * S - 2 * δ))
          = (6 * S) * p 0 := by
        linarith [htmulD, heq3]
      have c0 := mul_left_cancel₀ (ne_of_gt hS6) key
      linarith [c0]
    · show t * (4 * S) + (1 - t) * (-2 * S) = p 1
      linarith [htmul]

/-- The outer triangle has three vertices. -/
private theorem len_ge_outerTri (S δ : ℝ) :
    3 ≤ [triA S δ, triC S, triD S δ].length := by simp

/-- The outer-triangle vertices have no duplicates. -/
private theorem nodup_outerTriVerts (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    List.Nodup [triA S δ, triC S, triD S δ] := by
  simp only [List.nodup_cons]
  refine ⟨?_, ?_, ?_, List.nodup_nil⟩
  · simp [triA_ne_triC S δ hS hδ, triA_ne_triD S δ hδ]
  · simp [triC_ne_triD S δ hS]
  · simp

/-- No outer-triangle edge occurrence is degenerate. -/
private theorem noZero_outerTriVerts (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    ∀ e ∈ cyclicEdges [triA S δ, triC S, triD S δ], e.1 ≠ e.2 := by
  have heq : cyclicEdges [triA S δ, triC S, triD S δ] =
      [(triA S δ, triC S), (triC S, triD S δ),
        (triD S δ, triA S δ)] := rfl
  intro e he
  rw [heq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact triA_ne_triC S δ hS hδ
  · exact triC_ne_triD S δ hS
  · exact (triA_ne_triD S δ hδ).symm

/-- The outer triangle satisfies occurrence-based simplicity. -/
theorem simple_outerTri (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    PolySimple [triA S δ, triC S, triD S δ] := by
  refine ⟨len_ge_outerTri S δ, nodup_outerTriVerts S δ hS hδ,
    noZero_outerTriVerts S δ hS hδ, ?_⟩
  intro i j hi hj hne
  have hi3 : i < 3 := hi
  have hj3 : j < 3 := hj
  interval_cases i <;> interval_cases j
  · exact absurd rfl hne
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({triA S δ, triC S} : Set plane) ∩
          ({triC S, triD S δ} : Set plane)),
        (segment ℝ (triA S δ) (triC S) ∩
          segment ℝ (triC S) (triD S δ) : Set plane) = {p}
      exact ⟨triC S, by simp, seg_triAC_triCD_inter S δ hS⟩
    · show edgeAdjacent 0 1 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({triA S δ, triC S} : Set plane) ∩
          ({triD S δ, triA S δ} : Set plane)),
        (segment ℝ (triA S δ) (triC S) ∩
          segment ℝ (triD S δ) (triA S δ) : Set plane) = {p}
      refine ⟨triA S δ, by simp, ?_⟩
      rw [Set.inter_comm]
      exact seg_triDA_triAC_inter S δ hS
    · show edgeAdjacent 0 2 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({triC S, triD S δ} : Set plane) ∩
          ({triA S δ, triC S} : Set plane)),
        (segment ℝ (triC S) (triD S δ) ∩
          segment ℝ (triA S δ) (triC S) : Set plane) = {p}
      refine ⟨triC S, by simp, ?_⟩
      rw [Set.inter_comm]
      exact seg_triAC_triCD_inter S δ hS
    · show edgeAdjacent 1 0 3
      unfold edgeAdjacent
      decide
  · exact absurd rfl hne
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({triC S, triD S δ} : Set plane) ∩
          ({triD S δ, triA S δ} : Set plane)),
        (segment ℝ (triC S) (triD S δ) ∩
          segment ℝ (triD S δ) (triA S δ) : Set plane) = {p}
      exact ⟨triD S δ, by simp, seg_triCD_triDA_inter S δ hS hδ⟩
    · show edgeAdjacent 1 2 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({triD S δ, triA S δ} : Set plane) ∩
          ({triA S δ, triC S} : Set plane)),
        (segment ℝ (triD S δ) (triA S δ) ∩
          segment ℝ (triA S δ) (triC S) : Set plane) = {p}
      exact ⟨triA S δ, by simp, seg_triDA_triAC_inter S δ hS⟩
    · show edgeAdjacent 2 0 3
      unfold edgeAdjacent
      decide
  · refine ⟨fun _ => ?_, fun h => absurd ?_ h⟩
    · show ∃ p ∈ (({triD S δ, triA S δ} : Set plane) ∩
          ({triC S, triD S δ} : Set plane)),
        (segment ℝ (triD S δ) (triA S δ) ∩
          segment ℝ (triC S) (triD S δ) : Set plane) = {p}
      refine ⟨triD S δ, by simp, ?_⟩
      rw [Set.inter_comm]
      exact seg_triCD_triDA_inter S δ hS hδ
    · show edgeAdjacent 2 1 3
      unfold edgeAdjacent
      decide
  · exact absurd rfl hne

/-- DEFINITIONAL computation: the outer-triangle edge list. -/
private theorem outerTri_cyclicEdges (S δ : ℝ) :
    cyclicEdges [triA S δ, triC S, triD S δ] =
      [(triA S δ, triC S), (triC S, triD S δ),
        (triD S δ, triA S δ)] := rfl

/-- The outer-triangle boundary chain is the union of its three sides. -/
private theorem outerTri_boundary_unfold (S δ : ℝ) :
    boundarySet [triA S δ, triC S, triD S δ] =
      segment ℝ (triA S δ) (triC S) ∪ segment ℝ (triC S) (triD S δ) ∪
        segment ℝ (triD S δ) (triA S δ) := by
  have h : boundarySet [triA S δ, triC S, triD S δ] =
      {p | ∃ e ∈ ([(triA S δ, triC S), (triC S, triD S δ),
        (triD S δ, triA S δ)] : List (plane × plane)),
        p ∈ segment ℝ e.1 e.2} := by
    unfold boundarySet
    rw [outerTri_cyclicEdges]
  rw [h]
  ext p
  simp only [mem_ofPred_eq, mem_union, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, hp⟩
    rcases he with rfl | rfl | rfl
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp
  · rintro ((h1 | h2) | h3)
    · exact ⟨(triA S δ, triC S), Or.inl rfl, h1⟩
    · exact ⟨(triC S, triD S δ), Or.inr (Or.inl rfl), h2⟩
    · exact ⟨(triD S δ, triA S δ), Or.inr (Or.inr rfl), h3⟩

/-- The frontier of the explicit outer triangle is its boundary chain. -/
theorem frontier_outerTriRegion (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    frontier (outerTriRegion S δ) =
      boundarySet [triA S δ, triC S, triD S δ] := by
  rw [IsClosed.frontier_eq (isClosed_outerTriRegion S δ),
    interior_outerTriRegion_eq S δ hS,
    outerTri_boundary_unfold S δ]
  ext p
  simp only [outerTriRegion, outerTriInterior, mem_ofPred_eq, mem_sdiff,
    mem_union]
  constructor
  · rintro ⟨⟨hle1, hle2, hle3⟩, hnot⟩
    have hdisj : p 1 = -2 * S ∨
        6 * S * p 0 + (6 * S + δ) * p 1 = 6 * S ^ 2 - 2 * S * δ ∨
        -6 * S * p 0 + δ * p 1 = 18 * S ^ 2 + 10 * S * δ := by
      by_contra hcon
      have hne1 : p 1 ≠ -2 * S := fun heq => hcon (Or.inl heq)
      have hne2 : 6 * S * p 0 + (6 * S + δ) * p 1 ≠ 6 * S ^ 2 - 2 * S * δ :=
        fun heq => hcon (Or.inr (Or.inl heq))
      have hne3 : -6 * S * p 0 + δ * p 1 ≠ 18 * S ^ 2 + 10 * S * δ :=
        fun heq => hcon (Or.inr (Or.inr heq))
      have hf1 : -2 * S < p 1 := lt_of_le_of_ne' hle1 hne1
      have hf2 : 6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ :=
        lt_of_le_of_ne hle2 hne2
      have hf3 : -6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ :=
        lt_of_le_of_ne hle3 hne3
      exact hnot ⟨hf1, hf2, hf3⟩
    rcases hdisj with heq1 | heq2 | heq3
    · have hmem : p ∈ segment ℝ (triA S δ) (triC S) :=
        (seg_mem_AC_iff S δ hS hδ p).mpr ⟨heq1, hle2, hle3⟩
      exact Or.inl (Or.inl hmem)
    · have hmem : p ∈ segment ℝ (triC S) (triD S δ) :=
        (seg_mem_CD_iff S δ hS hδ p).mpr ⟨hle1, heq2, hle3⟩
      exact Or.inl (Or.inr hmem)
    · have hmem : p ∈ segment ℝ (triD S δ) (triA S δ) :=
        (seg_mem_DA_iff S δ hS hδ p).mpr ⟨hle1, hle2, heq3⟩
      exact Or.inr hmem
  · rintro ((hAC | hCD) | hDA)
    · obtain ⟨heq1, hle2, hle3⟩ := (seg_mem_AC_iff S δ hS hδ p).mp hAC
      refine ⟨⟨le_of_eq heq1.symm, hle2, hle3⟩, ?_⟩
      rintro ⟨hf1, _hf2, _hf3⟩
      linarith [heq1]
    · obtain ⟨hle1, heq2, hle3⟩ := (seg_mem_CD_iff S δ hS hδ p).mp hCD
      refine ⟨⟨hle1, le_of_eq heq2, hle3⟩, ?_⟩
      rintro ⟨_hf1, hf2, _hf3⟩
      linarith [heq2]
    · obtain ⟨hle1, hle2, heq3⟩ := (seg_mem_DA_iff S δ hS hδ p).mp hDA
      refine ⟨⟨hle1, hle2, le_of_eq heq3⟩, ?_⟩
      rintro ⟨_hf1, _hf2, hf3⟩
      linarith [heq3]

/-- The outer triangle as a `Poly` instance. -/
def outerTriPoly (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) : Poly :=
  { vertices := [triA S δ, triC S, triD S δ]
    region := outerTriRegion S δ
    boundary_eq := frontier_outerTriRegion S δ hS hδ
    closed_region := isClosed_outerTriRegion S δ
    bounded := isBounded_outerTriRegion S δ hS hδ
    interior_nonempty := interiorNonempty_outerTriRegion S δ hS hδ
    simple := simple_outerTri S δ hS hδ }

/-- The outer-triangle `Poly` has the expected vertices. -/
theorem outerTriPoly_vertices (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    (outerTriPoly S δ hS hδ).vertices = [triA S δ, triC S, triD S δ] :=
  rfl

/-- The outer-triangle `Poly` has the expected region. -/
theorem outerTriPoly_region (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    (outerTriPoly S δ hS hδ).region = outerTriRegion S δ :=
  rfl

/-- The quarter box lies in the interior of the outer-triangle region. -/
theorem mem_interior_outerTriPoly_of_quarterBox (S δ : ℝ) (hS : 0 < S)
    (hδ : 0 < δ) (hδS : δ < S) {p : plane}
    (hx : |p 0| ≤ S / 4) (hy : |p 1| ≤ S / 4) :
    p ∈ interior (outerTriPoly S δ hS hδ).region := by
  rw [outerTriPoly_region, interior_outerTriRegion_eq S δ hS]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  refine ⟨by linarith, ?_, ?_⟩ <;>
    nlinarith [mul_pos hS hS, mul_pos hS hδ]

/-- Convex combinations of quarter-box points stay in the quarter box. -/
private theorem mem_quarterBox_of_convex_comb {S : ℝ} {x y : plane}
    (hx : |x 0| < S / 4 ∧ |x 1| < S / 4)
    (hy : |y 0| < S / 4 ∧ |y 1| < S / 4) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    |(a • x + b • y) 0| < S / 4 ∧ |(a • x + b • y) 1| < S / 4 := by
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h0, h1]
  refine ⟨?_, ?_⟩
  · calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < S / 4 := convex_Iio (S / 4) hx.1 hy.1 ha hb hab
  · calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < S / 4 := convex_Iio (S / 4) hx.2 hy.2 ha hb hab

/-- A ray from a point of a closed bounded set reaches its frontier. -/
private theorem exists_add_smul_mem_frontier_of_mem {s : Set plane}
    (hsclosed : IsClosed s) (hsb : Bornology.IsBounded s)
    {p : plane} (hp : p ∈ s) {u : plane} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ p + t • u ∈ frontier s := by
  set T : Set ℝ := {t | 0 ≤ t ∧ p + t • u ∈ s}
  have h0mem : (0 : ℝ) ∈ T := ⟨le_refl 0, by simpa using hp⟩
  have hne : T.Nonempty := ⟨0, h0mem⟩
  have hcont : Continuous fun t : ℝ => p + t • u := by fun_prop
  have hTclosed : IsClosed T := by
    have hTeq : T = Set.Ici 0 ∩ (fun t : ℝ => p + t • u) ⁻¹' s := rfl
    rw [hTeq]
    exact IsClosed.inter isClosed_Ici (IsClosed.preimage hcont hsclosed)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hsb
  have hnpos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hbdd : BddAbove T := by
    refine ⟨(C + ‖p‖) / ‖u‖, fun t ht => ?_⟩
    obtain ⟨ht0, hmem⟩ := ht
    have hdist : dist (p + t • u) p ≤ C + ‖p‖ := by
      rw [dist_eq_norm]
      calc ‖(p + t • u) - p‖ ≤ ‖p + t • u‖ + ‖p‖ := norm_sub_le _ _
        _ ≤ C + ‖p‖ := by linarith [hC _ hmem]
    have htu : t * ‖u‖ = dist (p + t • u) p := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0]
    rw [le_div_iff₀ hnpos]
    linarith [htu, hdist]
  set tstar : ℝ := sSup T
  have htstar_mem : tstar ∈ T := by
    have h1 : tstar ∈ closure T := csSup_mem_closure hne hbdd
    rw [hTclosed.closure_eq] at h1
    exact h1
  obtain ⟨ht0, hqmem⟩ := htstar_mem
  refine ⟨tstar, ht0, ?_⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hqmem, ?_⟩
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ => p + (tstar + 1 / ((n : ℝ) + 1)) • u, ?_, ?_⟩
  · intro n hcon
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnn : (0 : ℝ) ≤ tstar + 1 / ((n : ℝ) + 1) := by
      linarith [ht0, hpos.le]
    have hmemT : tstar + 1 / ((n : ℝ) + 1) ∈ T := ⟨hnn, hcon⟩
    have hle : tstar + 1 / ((n : ℝ) + 1) ≤ tstar := le_csSup hbdd hmemT
    linarith
  · have hseq : Filter.Tendsto (fun n : ℕ => tstar + 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhds tstar) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun n : ℕ => tstar + 1 / ((n : ℝ) + 1)) Filter.atTop
          (nhds (tstar + 0)) :=
        tendsto_const_nhds.add h1
      simpa using h2
    exact (hcont.tendsto tstar).comp hseq

/-- A closed bounded region whose frontier lies inside a convex set
lies inside it. -/
private theorem subset_convex_of_frontier_subset {s U : Set plane}
    (hUconv : Convex ℝ U) (hsclosed : IsClosed s)
    (hsb : Bornology.IsBounded s) (hfront : frontier s ⊆ U) :
    s ⊆ U := by
  intro p hp
  set u0 : plane := !₂[1, 0] with hu0def
  have hu0ne : u0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun q : plane => q 0) h
    simp [hu0def] at h0
  obtain ⟨t1, ht1, hq1⟩ :=
    exists_add_smul_mem_frontier_of_mem hsclosed hsb hp hu0ne
  obtain ⟨t2, ht2, hq2⟩ :=
    exists_add_smul_mem_frontier_of_mem hsclosed hsb hp
      (neg_ne_zero.mpr hu0ne)
  have hU1 : p + t1 • u0 ∈ U := hfront hq1
  have hU2 : p + t2 • (-u0) ∈ U := hfront hq2
  by_cases ht10 : t1 = 0
  · subst ht10
    simpa using hU1
  · by_cases ht20 : t2 = 0
    · subst ht20
      simpa using hU2
    · have ht1pos : (0 : ℝ) < t1 := lt_of_le_of_ne' ht1 ht10
      have ht2pos : (0 : ℝ) < t2 := lt_of_le_of_ne' ht2 ht20
      have hpos : (0 : ℝ) < t1 + t2 := add_pos ht1pos ht2pos
      set lam : ℝ := t2 / (t1 + t2) with hlamdef
      have hlam1 : 1 - lam = t1 / (t1 + t2) := by
        rw [hlamdef]
        field_simp
        ring
      have hlam0 : 0 ≤ lam := div_nonneg ht2 (le_of_lt hpos)
      have hlam1nn : 0 ≤ 1 - lam := by
        rw [hlam1]
        exact div_nonneg ht1 (le_of_lt hpos)
      have hsum : lam + (1 - lam) = 1 := by ring
      have key : lam * t1 = (1 - lam) * t2 := by
        rw [hlamdef, hlam1]
        ring
      have hvec : lam • (p + t1 • u0) + (1 - lam) • (p + t2 • (-u0)) = p := by
        simp only [smul_add, smul_smul]
        rw [key]
        have e3 : ((1 - lam) * t2) • u0 + ((1 - lam) * t2) • (-u0) = 0 := by
          rw [smul_neg, add_neg_cancel]
        have e4 : lam • p + (1 - lam) • p = p := by
          rw [← add_smul, hsum, one_smul]
        calc lam • p + ((1 - lam) * t2) • u0 +
              ((1 - lam) • p + ((1 - lam) * t2) • (-u0))
            = (lam • p + (1 - lam) • p) +
              (((1 - lam) * t2) • u0 + ((1 - lam) * t2) • (-u0)) := by abel
          _ = p + 0 := by rw [e4, e3]
          _ = p := add_zero p
      have hmem : p ∈ segment ℝ (p + t1 • u0) (p + t2 • (-u0)) :=
        ⟨lam, 1 - lam, hlam0, hlam1nn, hsum, hvec⟩
      exact hUconv.segment_subset hU1 hU2 hmem

/-- Every obstacle region lies in the open quarter box when all its
vertices do. -/
theorem region_subset_quarterBoxInterior {S : ℝ} {P : Poly}
    (hverts : ∀ v ∈ P.vertices, |v 0| < S / 4 ∧ |v 1| < S / 4) :
    P.region ⊆ {p : plane | |p 0| < S / 4 ∧ |p 1| < S / 4} := by
  have hUconv : Convex ℝ {p : plane | |p 0| < S / 4 ∧ |p 1| < S / 4} := by
    intro x hx y hy a b ha hb hab
    exact mem_quarterBox_of_convex_comb hx hy ha hb hab
  refine subset_convex_of_frontier_subset hUconv P.closed_region P.bounded ?_
  rw [P.boundary_eq]
  intro p hp
  obtain ⟨e, he, hseg⟩ := hp
  obtain ⟨he1, he2⟩ := VerticalDecomposition.mem_cyclicEdges_endpoints P.vertices e he
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  rw [← h]
  exact mem_quarterBox_of_convex_comb (hverts e.1 he1) (hverts e.2 he2) ha hb
    hab

/-- The open outer triangle is convex. -/
private theorem convex_outerTriInterior (S δ : ℝ) :
    Convex ℝ (outerTriInterior S δ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have g1 : -2 * S < (a • x + b • y) 1 := by
    rw [h1]
    exact convex_Ioi (-2 * S) hx1 hy1 ha hb hab
  have g2 : 6 * S * ((a • x + b • y) 0) + (6 * S + δ) * ((a • x + b • y) 1) <
      6 * S ^ 2 - 2 * S * δ := by
    have hf : 6 * S * ((a • x + b • y) 0) + (6 * S + δ) * ((a • x + b • y) 1)
        = a * (6 * S * (x 0) + (6 * S + δ) * (x 1)) +
          b * (6 * S * (y 0) + (6 * S + δ) * (y 1)) := by
      rw [h0, h1]
      ring
    rw [hf]
    exact convex_Iio (6 * S ^ 2 - 2 * S * δ) hx2 hy2 ha hb hab
  have g3 : -6 * S * ((a • x + b • y) 0) + δ * ((a • x + b • y) 1) <
      18 * S ^ 2 + 10 * S * δ := by
    have hf : -6 * S * ((a • x + b • y) 0) + δ * ((a • x + b • y) 1)
        = a * (-6 * S * (x 0) + δ * (x 1)) +
          b * (-6 * S * (y 0) + δ * (y 1)) := by
      rw [h0, h1]
      ring
    rw [hf]
    exact convex_Iio (18 * S ^ 2 + 10 * S * δ) hx3 hy3 ha hb hab
  exact ⟨g1, g2, g3⟩

/-- Every obstacle closure lies strictly inside the outer triangle when
all its vertices lie in the quarter box. -/
theorem closure_subset_interior_outerTriPoly {S δ : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hδS : δ < S) {P : Poly}
    (hverts : ∀ v ∈ P.vertices, |v 0| ≤ S / 4 ∧ |v 1| ≤ S / 4) :
    closure P.region ⊆ interior (outerTriPoly S δ hS hδ).region := by
  rw [P.closed_region.closure_eq, outerTriPoly_region,
    interior_outerTriRegion_eq S δ hS]
  have hconv : Convex ℝ (outerTriInterior S δ) := convex_outerTriInterior S δ
  refine subset_convex_of_frontier_subset hconv P.closed_region P.bounded ?_
  rw [P.boundary_eq]
  intro p hp
  obtain ⟨e, he, hseg⟩ := hp
  obtain ⟨he1, he2⟩ := VerticalDecomposition.mem_cyclicEdges_endpoints P.vertices e he
  have hm1 : e.1 ∈ outerTriInterior S δ := by
    have hv := hverts e.1 he1
    have hmem : e.1 ∈ interior (outerTriPoly S δ hS hδ).region :=
      mem_interior_outerTriPoly_of_quarterBox S δ hS hδ hδS hv.1 hv.2
    rwa [outerTriPoly_region, interior_outerTriRegion_eq S δ hS] at hmem
  have hm2 : e.2 ∈ outerTriInterior S δ := by
    have hv := hverts e.2 he2
    have hmem : e.2 ∈ interior (outerTriPoly S δ hS hδ).region :=
      mem_interior_outerTriPoly_of_quarterBox S δ hS hδ hδS hv.1 hv.2
    rwa [outerTriPoly_region, interior_outerTriRegion_eq S δ hS] at hmem
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  rw [← h]
  exact hconv hm1 hm2 ha hb hab

/-- DEFINITIONAL: obstacle x-coordinates are pairwise distinct. -/
def ObstaclesGP (obs : List Poly) : Prop :=
  generalPositionOf (obs.map Poly.vertices).flatten

/-- DEFINITIONAL: obstacle closures are pairwise disjoint. -/
def ObstaclesDisjoint (obs : List Poly) : Prop :=
  obs.Pairwise (fun h₁ h₂ : Poly =>
    Disjoint (closure h₁.region) (closure h₂.region))

/-- DEFINITIONAL: the whole-plane free space outside all obstacles. -/
def planeFree (obs : List Poly) : Set plane := (holeUnion obs)ᶜ

private theorem exists_forall_mem_abs_lt (l : List ℝ) :
    ∃ R : ℝ, ∀ x ∈ l, |x| < R := by
  induction l with
  | nil => exact ⟨0, fun x hx => absurd hx List.not_mem_nil⟩
  | cons h t ih =>
    obtain ⟨R₀, hR₀⟩ := ih
    refine ⟨max (|h| + 1) R₀, fun x hx => ?_⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (hR₀ x hxt) (le_max_right _ _)

private theorem pairwise_xCoords_append {vs ws : List plane}
    (hvs : generalPositionOf vs) (hws : generalPositionOf ws)
    (hcross : ∀ v ∈ vs, ∀ w ∈ ws, v 0 ≠ w 0) :
    generalPositionOf (vs ++ ws) := by
  unfold generalPositionOf xCoordsOf at hvs hws ⊢
  rw [List.map_append, List.pairwise_append]
  refine ⟨hvs, hws, fun x hx y hy => ?_⟩
  obtain ⟨v, hvv, hvx⟩ := List.mem_map.mp hx
  obtain ⟨w, hww, hwy⟩ := List.mem_map.mp hy
  subst hvx
  subst hwy
  exact hcross v hvv w hww

/-- The bounded workspace with the obstacles as holes inside the outer
triangle at scale `4 * R + 4` with x-offset `δ`. Query enclosure is
established separately by `exists_boundedWorkspace`. -/
def boundedWorkspace {obs : List Poly} (hdis : ObstaclesDisjoint obs)
    {R δ : ℝ} (hS : 0 < 4 * R + 4) (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) : Workspace :=
  { outer := outerTriPoly (4 * R + 4) δ hS hδ
    holes := obs
    hole_inside := by
      intro P hPmem
      have h4 : (4 * R + 4) / 4 = R + 1 := by ring
      have hv := hverts P hPmem
      refine closure_subset_interior_outerTriPoly hS hδ hδS ?_
      intro v hvmem
      obtain ⟨h0, h1⟩ := hv v hvmem
      rw [h4]
      exact ⟨h0, h1⟩
    holes_disjoint := hdis }

theorem boundedWorkspace_outer {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ} (hS : 0 < 4 * R + 4)
    (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) :
    (boundedWorkspace hdis hS hδ hδS hverts).outer =
      outerTriPoly (4 * R + 4) δ hS hδ :=
  rfl

theorem boundedWorkspace_holes {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ} (hS : 0 < 4 * R + 4)
    (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) :
    (boundedWorkspace hdis hS hδ hδS hverts).holes = obs :=
  rfl

theorem boundedWorkspace_vertexCount {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ} (hS : 0 < 4 * R + 4)
    (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) :
    (boundedWorkspace hdis hS hδ hδS hverts).vertexCount =
      3 + ((obs.map Poly.vertices).map List.length).sum := by
  simp [Workspace.vertexCount_eq, boundedWorkspace_outer,
    boundedWorkspace_holes, outerTriPoly_vertices]

/-- For every whole-plane query there is an enclosing bounded
workspace in general position whose holes are the obstacles, with
three extra vertices of overhead. -/
theorem exists_boundedWorkspace {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} (hqI : qI ∈ planeFree obs)
    (hqG : qG ∈ planeFree obs) :
    ∃ W : Workspace, W.holes = obs ∧ W.GeneralPosition ∧
      W.vertexCount = 3 + ((obs.map Poly.vertices).map List.length).sum ∧
      qI ∈ W.freeSpace ∧ qG ∈ W.freeSpace := by
  set cl : List ℝ := (obs.map Poly.vertices).flatten.map (fun p => p 0) ++
    (obs.map Poly.vertices).flatten.map (fun p => p 1) ++
    [qI 0, qI 1, qG 0, qG 1] with hcl
  obtain ⟨R₀, hR₀⟩ := exists_forall_mem_abs_lt cl
  have hmem_fl : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      v ∈ (obs.map Poly.vertices).flatten := by
    intro P hP v hv
    rw [List.mem_flatten]
    exact ⟨P.vertices, List.mem_map.mpr ⟨P, hP, rfl⟩, hv⟩
  have hmem_x : ∀ P ∈ obs, ∀ v ∈ P.vertices, v 0 ∈ cl := by
    intro P hP v hv
    rw [hcl, List.mem_append, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨v, hmem_fl P hP v hv, rfl⟩))
  have hmem_y : ∀ P ∈ obs, ∀ v ∈ P.vertices, v 1 ∈ cl := by
    intro P hP v hv
    rw [hcl, List.mem_append, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨v, hmem_fl P hP v hv, rfl⟩))
  have hmem_qI0 : qI 0 ∈ cl := by simp [hcl]
  have hmem_qI1 : qI 1 ∈ cl := by simp [hcl]
  have hmem_qG0 : qG 0 ∈ cl := by simp [hcl]
  have hmem_qG1 : qG 1 ∈ cl := by simp [hcl]
  have hR₀pos : 0 < R₀ :=
    lt_of_le_of_lt (abs_nonneg (qI 0)) (hR₀ _ hmem_qI0)
  have hbnd : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| < R₀ ∧ |v 1| < R₀ := by
    intro P hP v hv
    exact ⟨hR₀ _ (hmem_x P hP v hv), hR₀ _ (hmem_y P hP v hv)⟩
  have hqI0lt : |qI 0| < R₀ := hR₀ _ hmem_qI0
  have hqI1lt : |qI 1| < R₀ := hR₀ _ hmem_qI1
  have hqG0lt : |qG 0| < R₀ := hR₀ _ hmem_qG0
  have hqG1lt : |qG 1| < R₀ := hR₀ _ hmem_qG1
  have hS : 0 < 4 * (R₀ + 1) + 4 := by linarith
  have hδ : (0 : ℝ) < 1 := zero_lt_one
  have hδS : (1 : ℝ) < 4 * (R₀ + 1) + 4 := by linarith
  have hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ (R₀ + 1) + 1 ∧ |v 1| ≤ (R₀ + 1) + 1 := by
    intro P hP v hv
    obtain ⟨h0, h1⟩ := hbnd P hP v hv
    constructor <;> linarith
  refine ⟨boundedWorkspace hdis hS hδ hδS hverts, ?_, ?_, ?_, ?_, ?_⟩
  · exact boundedWorkspace_holes hdis hS hδ hδS hverts
  · have htri : generalPositionOf [triA (4 * (R₀ + 1) + 4) 1,
        triC (4 * (R₀ + 1) + 4), triD (4 * (R₀ + 1) + 4) 1] := by
      unfold generalPositionOf xCoordsOf
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
        triA_x, triC_x, triD_x, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · linarith
        · linarith
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        linarith
    have hcross : ∀ v ∈ [triA (4 * (R₀ + 1) + 4) 1,
        triC (4 * (R₀ + 1) + 4), triD (4 * (R₀ + 1) + 4) 1],
        ∀ w ∈ (obs.map Poly.vertices).flatten, v 0 ≠ w 0 := by
      intro v hv w hw
      have hw0mem : w 0 ∈ cl := by
        rw [hcl, List.mem_append, List.mem_append]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩))
      have hwb := hR₀ _ hw0mem
      rw [abs_lt] at hwb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · rw [triA_x]; linarith
      · rw [triC_x]; linarith
      · rw [triD_x]; linarith
    have hGPW := pairwise_xCoords_append htri hGP hcross
    exact hGPW
  · exact boundedWorkspace_vertexCount hdis hS hδ hδS hverts
  · have hqI0le : |qI 0| ≤ (4 * (R₀ + 1) + 4) / 4 := by
      linarith
    have hqI1le : |qI 1| ≤ (4 * (R₀ + 1) + 4) / 4 := by
      linarith
    refine ⟨?_, ?_⟩
    · exact mem_interior_outerTriPoly_of_quarterBox _ _ hS hδ hδS
        hqI0le hqI1le
    · exact hqI
  · have hqG0le : |qG 0| ≤ (4 * (R₀ + 1) + 4) / 4 := by
      linarith
    have hqG1le : |qG 1| ≤ (4 * (R₀ + 1) + 4) / 4 := by
      linarith
    refine ⟨?_, ?_⟩
    · exact mem_interior_outerTriPoly_of_quarterBox _ _ hS hδ hδS
        hqG0le hqG1le
    · exact hqG

/-- Clamp a real into the closed interval around 0 of radius c. -/
private def clamp01 (c x : ℝ) : ℝ := max (-c) (min c x)

private theorem continuous_clamp01 (c : ℝ) : Continuous (clamp01 c) := by
  unfold clamp01
  fun_prop

private theorem clamp01_of_abs_le {c x : ℝ} (h : |x| ≤ c) :
    clamp01 c x = x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  unfold clamp01
  rw [min_eq_right hhi, max_eq_right hlo]

private theorem abs_clamp01_le {c x : ℝ} (hc : 0 ≤ c) :
    |clamp01 c x| ≤ c := by
  unfold clamp01
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Clamp a plane point coordinatewise into the square of radius c. -/
private def clampPlane (c : ℝ) (p : plane) : plane :=
  !₂[clamp01 c (p 0), clamp01 c (p 1)]

private theorem continuous_clampPlane (c : ℝ) :
    Continuous (clampPlane c) := by
  have h0 : Continuous fun p : plane => clamp01 c (p 0) :=
    (continuous_clamp01 c).comp (by fun_prop)
  have h1 : Continuous fun p : plane => clamp01 c (p 1) :=
    (continuous_clamp01 c).comp (by fun_prop)
  unfold clampPlane
  fun_prop

private theorem clampPlane_coord (c : ℝ) (p : plane) (i : Fin 2) :
    clampPlane c p i = clamp01 c (p i) := by
  unfold clampPlane
  fin_cases i <;> simp

private theorem abs_clampPlane_coord_le {c : ℝ} (hc : 0 ≤ c)
    (p : plane) (i : Fin 2) : |clampPlane c p i| ≤ c := by
  rw [clampPlane_coord]
  exact abs_clamp01_le hc

private theorem clampPlane_eq_self {c : ℝ} {p : plane}
    (h0 : |p 0| ≤ c) (h1 : |p 1| ≤ c) : clampPlane c p = p := by
  ext i
  fin_cases i
  · rw [clampPlane_coord]
    exact clamp01_of_abs_le h0
  · rw [clampPlane_coord]
    exact clamp01_of_abs_le h1

/-- Clamping into a square strictly containing the obstacles sends
whole-plane free paths to bounded free paths. -/
private theorem clamp_mem_planeFree {obs : List Poly} {R : ℝ}
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| < R + 1 ∧ |v 1| < R + 1)
    {p : plane} (hp : p ∈ planeFree obs) :
    clampPlane (R + 1) p ∈ planeFree obs := by
  have hmem_iff : ∀ (l : List Poly) (q : plane),
      q ∈ holeUnion l ↔ ∃ P ∈ l, q ∈ P.region := by
    intro l q
    induction l with
    | nil => simp [holeUnion_nil]
    | cons h t ih =>
      rw [holeUnion_cons]
      simp only [Set.mem_union]
      constructor
      · rintro (hmem | hmem)
        · exact ⟨h, List.mem_cons.mpr (Or.inl rfl), hmem⟩
        · obtain ⟨P, hP, hreg⟩ := ih.mp hmem
          exact ⟨P, List.mem_cons.mpr (Or.inr hP), hreg⟩
      · rintro ⟨P, hP, hreg⟩
        rw [List.mem_cons] at hP
        rcases hP with rfl | hP
        · exact Or.inl hreg
        · exact Or.inr (ih.mpr ⟨P, hP, hreg⟩)
  have hreal : ∀ {c x : ℝ}, 0 ≤ c → |clamp01 c x| < c →
      clamp01 c x = x ∧ |x| < c := by
    intro c x hc h
    have hnc : -c ≤ c := by linarith
    rcases lt_or_ge x (-c) with hxlo | hxlo
    · have hxc : x ≤ c := le_trans (le_of_lt hxlo) hnc
      have hmin : min c x = x := min_eq_right hxc
      have hmax : max (-c) x = -c := max_eq_left (le_of_lt hxlo)
      unfold clamp01 at h
      rw [hmin, hmax, abs_neg] at h
      exact absurd (lt_of_le_of_lt (le_abs_self c) h) (lt_irrefl c)
    · rcases lt_or_ge x c with hxhi | hxhi
      · rcases eq_or_lt_of_le hxlo with rfl | hxlo'
        · have hmin : min c (-c) = -c := min_eq_right hnc
          have hmax : max (-c) (-c) = -c := max_eq_left (le_refl _)
          unfold clamp01 at h
          rw [hmin, hmax, abs_neg] at h
          exact absurd (lt_of_le_of_lt (le_abs_self c) h) (lt_irrefl c)
        · have hx : |x| < c := abs_lt.mpr ⟨hxlo', hxhi⟩
          exact ⟨clamp01_of_abs_le (le_of_lt hx), hx⟩
      · have hmin : min c x = c := min_eq_left hxhi
        have hmax : max (-c) c = c := max_eq_right hnc
        unfold clamp01 at h
        rw [hmin, hmax, abs_of_nonneg hc] at h
        exact absurd h (lt_irrefl c)
  unfold planeFree
  rw [Set.mem_compl_iff]
  intro hmem
  obtain ⟨P, hPobs, hPreg⟩ := (hmem_iff obs _).mp hmem
  have hpos : 0 < P.vertices.length :=
    lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (Poly.len_ge_three P)
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_length_pos hpos
  have hv0b := hverts P hPobs v0 hv0
  have hc : (0 : ℝ) ≤ R + 1 := le_of_lt (lt_of_le_of_lt (abs_nonneg _) hv0b.1)
  have h4 : (4 * R + 4) / 4 = R + 1 := by ring
  have hsub := region_subset_quarterBoxInterior (S := 4 * R + 4) (P := P)
    (fun v hv => by rw [h4]; exact hverts P hPobs v hv)
  obtain ⟨hb0, hb1⟩ := hsub hPreg
  rw [h4, clampPlane_coord] at hb0 hb1
  obtain ⟨heq0, hlt0⟩ := hreal hc hb0
  obtain ⟨heq1, hlt1⟩ := hreal hc hb1
  have hpt : clampPlane (R + 1) p = p :=
    clampPlane_eq_self (le_of_lt hlt0) (le_of_lt hlt1)
  have hmem2 : p ∈ holeUnion obs :=
    (hmem_iff obs p).mpr ⟨P, hPobs, by rw [← hpt]; exact hPreg⟩
  exact hp hmem2

private theorem clamp_mem_boundedWorkspace {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ}
    (hS : 0 < 4 * R + 4) (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1)
    {p : plane} (hp : p ∈ planeFree obs)
    (hpstr : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| < R + 1 ∧ |v 1| < R + 1) :
    clampPlane (R + 1) p ∈
      (boundedWorkspace hdis hS hδ hδS hverts).freeSpace := by
  have hc : (0 : ℝ) ≤ R + 1 := by linarith
  have h4 : (4 * R + 4) / 4 = R + 1 := by ring
  refine ⟨?_, ?_⟩
  · rw [boundedWorkspace_outer]
    refine mem_interior_outerTriPoly_of_quarterBox _ _ hS hδ hδS ?_ ?_
    · rw [h4]
      exact abs_clampPlane_coord_le hc _ _
    · rw [h4]
      exact abs_clampPlane_coord_le hc _ _
  · rw [boundedWorkspace_holes]
    exact clamp_mem_planeFree hpstr hp

/-- Whole-plane connectivity reduces to bounded-workspace
connectivity: for every query pair some enclosing workspace in
general position, with three extra vertices, has the same
path-connectedness answer. -/
theorem exists_boundedWorkspace_joinedIn {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} (hqI : qI ∈ planeFree obs)
    (hqG : qG ∈ planeFree obs) :
    ∃ W : Workspace, W.holes = obs ∧ W.GeneralPosition ∧
      W.vertexCount = 3 + ((obs.map Poly.vertices).map List.length).sum ∧
      (JoinedIn (planeFree obs) qI qG ↔ JoinedIn W.freeSpace qI qG) := by
  set cl : List ℝ := (obs.map Poly.vertices).flatten.map (fun p => p 0) ++
    (obs.map Poly.vertices).flatten.map (fun p => p 1) ++
    [qI 0, qI 1, qG 0, qG 1] with hcl
  obtain ⟨R₀, hR₀⟩ := exists_forall_mem_abs_lt cl
  have hmem_fl : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      v ∈ (obs.map Poly.vertices).flatten := by
    intro P hP v hv
    rw [List.mem_flatten]
    exact ⟨P.vertices, List.mem_map.mpr ⟨P, hP, rfl⟩, hv⟩
  have hmem_x : ∀ P ∈ obs, ∀ v ∈ P.vertices, v 0 ∈ cl := by
    intro P hP v hv
    rw [hcl, List.mem_append, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map.mpr ⟨v, hmem_fl P hP v hv, rfl⟩))
  have hmem_y : ∀ P ∈ obs, ∀ v ∈ P.vertices, v 1 ∈ cl := by
    intro P hP v hv
    rw [hcl, List.mem_append, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨v, hmem_fl P hP v hv, rfl⟩))
  have hmem_qI0 : qI 0 ∈ cl := by simp [hcl]
  have hmem_qI1 : qI 1 ∈ cl := by simp [hcl]
  have hmem_qG0 : qG 0 ∈ cl := by simp [hcl]
  have hmem_qG1 : qG 1 ∈ cl := by simp [hcl]
  have hR₀pos : 0 < R₀ :=
    lt_of_le_of_lt (abs_nonneg (qI 0)) (hR₀ _ hmem_qI0)
  have hbnd : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| < R₀ ∧ |v 1| < R₀ := by
    intro P hP v hv
    exact ⟨hR₀ _ (hmem_x P hP v hv), hR₀ _ (hmem_y P hP v hv)⟩
  have hqI0lt : |qI 0| < R₀ := hR₀ _ hmem_qI0
  have hqI1lt : |qI 1| < R₀ := hR₀ _ hmem_qI1
  have hqG0lt : |qG 0| < R₀ := hR₀ _ hmem_qG0
  have hqG1lt : |qG 1| < R₀ := hR₀ _ hmem_qG1
  have hS : 0 < 4 * R₀ + 4 := by linarith
  have hδ : (0 : ℝ) < 1 := zero_lt_one
  have hδS : (1 : ℝ) < 4 * R₀ + 4 := by linarith
  have hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R₀ + 1 ∧ |v 1| ≤ R₀ + 1 := by
    intro P hP v hv
    obtain ⟨h0, h1⟩ := hbnd P hP v hv
    exact ⟨le_trans (le_of_lt h0) (by linarith),
      le_trans (le_of_lt h1) (by linarith)⟩
  have hpstr : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| < R₀ + 1 ∧ |v 1| < R₀ + 1 := by
    intro P hP v hv
    obtain ⟨h0, h1⟩ := hbnd P hP v hv
    exact ⟨lt_trans h0 (by linarith), lt_trans h1 (by linarith)⟩
  have hWh : (boundedWorkspace hdis hS hδ hδS hverts).holes = obs :=
    boundedWorkspace_holes hdis hS hδ hδS hverts
  have hGPW : (boundedWorkspace hdis hS hδ hδS hverts).GeneralPosition := by
    have htri : generalPositionOf [triA (4 * R₀ + 4) 1,
        triC (4 * R₀ + 4), triD (4 * R₀ + 4) 1] := by
      unfold generalPositionOf xCoordsOf
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
        triA_x, triC_x, triD_x, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · linarith
        · linarith
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        linarith
    have hcross : ∀ v ∈ [triA (4 * R₀ + 4) 1,
        triC (4 * R₀ + 4), triD (4 * R₀ + 4) 1],
        ∀ w ∈ (obs.map Poly.vertices).flatten, v 0 ≠ w 0 := by
      intro v hv w hw
      have hw0mem : w 0 ∈ cl := by
        rw [hcl, List.mem_append, List.mem_append]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩))
      have hwb := hR₀ _ hw0mem
      rw [abs_lt] at hwb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · rw [triA_x]; linarith
      · rw [triC_x]; linarith
      · rw [triD_x]; linarith
    have hGPW := pairwise_xCoords_append htri hGP hcross
    exact hGPW
  have hcount : (boundedWorkspace hdis hS hδ hδS hverts).vertexCount =
      3 + ((obs.map Poly.vertices).map List.length).sum :=
    boundedWorkspace_vertexCount hdis hS hδ hδS hverts
  have hqIfix : clampPlane (R₀ + 1) qI = qI :=
    clampPlane_eq_self (le_trans (le_of_lt hqI0lt) (by linarith))
      (le_trans (le_of_lt hqI1lt) (by linarith))
  have hqGfix : clampPlane (R₀ + 1) qG = qG :=
    clampPlane_eq_self (le_trans (le_of_lt hqG0lt) (by linarith))
      (le_trans (le_of_lt hqG1lt) (by linarith))
  have _hWqI : qI ∈ (boundedWorkspace hdis hS hδ hδS hverts).freeSpace := by
    have h := clamp_mem_boundedWorkspace hdis hS hδ hδS hverts hqI hpstr
    rwa [hqIfix] at h
  have _hWqG : qG ∈ (boundedWorkspace hdis hS hδ hδS hverts).freeSpace := by
    have h := clamp_mem_boundedWorkspace hdis hS hδ hδS hverts hqG hpstr
    rwa [hqGfix] at h
  have hsub : (boundedWorkspace hdis hS hδ hδS hverts).freeSpace ⊆
      planeFree obs := by
    intro x hx
    obtain ⟨-, hx2⟩ := hx
    rw [hWh] at hx2
    exact hx2
  have hiff : JoinedIn (planeFree obs) qI qG ↔
      JoinedIn (boundedWorkspace hdis hS hδ hδS hverts).freeSpace qI qG := by
    constructor
    · intro hJ
      obtain ⟨γ, hγ⟩ := hJ
      have hγ' : JoinedIn (boundedWorkspace hdis hS hδ hδS hverts).freeSpace
          (clampPlane (R₀ + 1) qI) (clampPlane (R₀ + 1) qG) :=
        ⟨γ.map (continuous_clampPlane _), fun t => by
          simp only [Path.map_coe, Function.comp_apply]
          exact clamp_mem_boundedWorkspace hdis hS hδ hδS hverts (hγ t) hpstr⟩
      rwa [hqIfix, hqGfix] at hγ'
    · intro hJ
      exact hJ.mono hsub
  exact ⟨_, hWh, hGPW, hcount, hiff⟩

/-- Whole-plane connectivity is decided by the incidence graph of
the vertical decomposition of an enclosing bounded workspace. -/
theorem exists_workspace_reachable_iff {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} (hqI : qI ∈ planeFree obs)
    (hqG : qG ∈ planeFree obs) :
    ∃ (W : Workspace) (hGPW : W.GeneralPosition),
      W.holes = obs ∧
      (VerticalDecomposition.verticalTrapDecomp W hGPW).m +
        (VerticalDecomposition.verticalTrapDecomp W hGPW).k ≤
        8 * (3 + ((obs.map Poly.vertices).map List.length).sum) ∧
      ∀ {cI cG : (VerticalDecomposition.verticalTrapDecomp W hGPW).Cell},
        qI ∈ (VerticalDecomposition.verticalTrapDecomp W hGPW).carrier cI →
        qG ∈ (VerticalDecomposition.verticalTrapDecomp W hGPW).carrier cG →
        (JoinedIn (planeFree obs) qI qG ↔
          (VerticalDecomposition.verticalTrapDecomp W hGPW).incidenceGraph.Reachable
            cI cG) := by
  obtain ⟨W, hWh, hGPW, hcount, hiff⟩ :=
    exists_boundedWorkspace_joinedIn hdis hGP hqI hqG
  refine ⟨W, hGPW, hWh, ?_, ?_⟩
  · calc (VerticalDecomposition.verticalTrapDecomp W hGPW).m +
          (VerticalDecomposition.verticalTrapDecomp W hGPW).k
        ≤ 8 * W.vertexCount :=
          VerticalDecomposition.verticalTrapDecomp_card_le hGPW
      _ = 8 * (3 + ((obs.map Poly.vertices).map List.length).sum) := by
          rw [hcount]
  · intro cI cG hcI hcG
    have hD := (VerticalDecomposition.verticalTrapDecomp W hGPW).reachable_iff_joinedIn
      W.isOpen_freeSpace hcI hcG
    rw [hiff]
    exact hD.symm
end Cslib.Planning.MotionPlanning.PolygonalWorkspace
