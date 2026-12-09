/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MixtilinearTouchChord
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the mixtilinear touch chord

The test triangle is the 3-4-5 right triangle with vertices at `(0, 0)`, `(4, 0)` and `(0, 3)`.
Its mixtilinear touchpoints are `(2, 0)` and `(0, 2)`, with midpoint `(1, 1)`, which is also
the incenter. The circle of radius `2` about `(2, 2)` is tangent to both legs and internally
tangent to the circumcircle of radius `5 / 2` about `(2, 3 / 2)`.
-/

namespace MathlibExtTest.Geometry.MixtilinearTouchChord

open AffineMap EuclideanGeometry EuclideanGeometry.Sphere
open scoped Affine RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def tA : Plane := pt 0 0
private def tB : Plane := pt 4 0
private def tC : Plane := pt 0 3
private def tX : Plane := pt 2 0
private def tY : Plane := pt 0 2
private def tO : Plane := pt 2 2
private noncomputable def tOc : Plane := pt 2 (3 / 2)
private def tom : Sphere Plane := ⟨tO, 2⟩

private theorem t_indep : AffineIndependent ℝ ![tA, tB, tC] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcoll
  obtain ⟨p₀, v, hp⟩ :=
    (collinear_iff_exists_forall_eq_smul_vadd ({tA, tB, tC} : Set Plane)).1 hcoll
  obtain ⟨ra, hra⟩ := hp tA (by simp)
  obtain ⟨rb, hrb⟩ := hp tB (by simp)
  obtain ⟨rc, hrc⟩ := hp tC (by simp)
  have hdet : (tB - tA) 0 * (tC - tA) 1 - (tB - tA) 1 * (tC - tA) 0 ≠ 0 := by
    norm_num [tA, tB, tC, pt, PiLp.sub_apply, PiLp.toLp_apply]
  apply hdet
  rw [hra, hrb, hrc]
  simp only [vadd_eq_add, add_sub_add_right_eq_sub, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private def tri345 : Affine.Triangle ℝ Plane := ⟨![tA, tB, tC], t_indep⟩

private theorem hpts0 : tri345.points 0 = tA := rfl
private theorem hpts1 : tri345.points 1 = tB := rfl
private theorem hpts2 : tri345.points 2 = tC := rfl

private theorem hDim345 : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

private theorem hlineX : AffineMap.lineMap tA tB (1 / 2 : ℝ) = tX := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [tA, tB, tX, pt, AffineMap.lineMap_apply_module',
    PiLp.toLp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

private theorem hlineY : AffineMap.lineMap tA tC (2 / 3 : ℝ) = tY := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [tA, tC, tY, pt, AffineMap.lineMap_apply_module',
    PiLp.toLp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

private theorem hXseg : tX ∈ affineSegment ℝ tA tB := by
  show tX ∈ AffineMap.lineMap tA tB '' Set.Icc (0 : ℝ) 1
  rw [Set.mem_image]
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hlineX⟩

private theorem hYseg : tY ∈ affineSegment ℝ tA tC := by
  show tY ∈ AffineMap.lineMap tA tC '' Set.Icc (0 : ℝ) 1
  rw [Set.mem_image]
  exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, hlineY⟩

private theorem hXne : tX ≠ tA := by
  intro h
  have h₀ := congrArg (fun Q : Plane => Q 0) h
  norm_num [tX, tA, pt, PiLp.toLp_apply] at h₀

private theorem hYne : tY ≠ tA := by
  intro h
  have h₁ := congrArg (fun Q : Plane => Q 1) h
  norm_num [tY, tA, pt, PiLp.toLp_apply] at h₁

private theorem hXmem : tX ∈ tom := by
  rw [mem_sphere]
  show dist (pt 2 0) (pt 2 2) = 2
  have hsum : (∑ i, dist ((pt 2 0 : Plane) i) ((pt 2 2 : Plane) i) ^ 2) = 2 ^ 2 := by
    rw [Fin.sum_univ_two]
    norm_num [pt, Real.dist_eq, PiLp.toLp_apply]
  rw [EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private theorem hYmem : tY ∈ tom := by
  rw [mem_sphere]
  show dist (pt 0 2) (pt 2 2) = 2
  have hsum : (∑ i, dist ((pt 0 2 : Plane) i) ((pt 2 2 : Plane) i) ^ 2) = 2 ^ 2 := by
    rw [Fin.sum_univ_two]
    norm_num [pt, Real.dist_eq, PiLp.toLp_apply]
  rw [EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private theorem hXspace : tX ∈ line[ℝ, tA, tB] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1 / 2, hlineX⟩

private theorem hYspace : tY ∈ line[ℝ, tA, tC] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨2 / 3, hlineY⟩

private theorem hXorth : line[ℝ, tA, tB] ≤ tom.orthRadius tX := by
  apply affineSpan_pair_le_of_mem_of_mem
  · rw [mem_orthRadius_iff_inner_left]
    norm_num [tA, tX, tO, tom, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, vsub_eq_sub]
  · rw [mem_orthRadius_iff_inner_left]
    norm_num [tB, tX, tO, tom, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, vsub_eq_sub]

private theorem hYorth : line[ℝ, tA, tC] ≤ tom.orthRadius tY := by
  apply affineSpan_pair_le_of_mem_of_mem
  · rw [mem_orthRadius_iff_inner_left]
    norm_num [tA, tY, tO, tom, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, vsub_eq_sub]
  · rw [mem_orthRadius_iff_inner_left]
    norm_num [tC, tY, tO, tom, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, vsub_eq_sub]

private theorem hXT : tom.IsTangentAt tX line[ℝ, tA, tB] := ⟨hXmem, hXspace, hXorth⟩
private theorem hYT : tom.IsTangentAt tY line[ℝ, tA, tC] := ⟨hYmem, hYspace, hYorth⟩

private theorem hmidBC : tOc = midpoint ℝ tB tC := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [tOc, tB, tC, pt, midpoint_eq_smul_add, invOf_eq_inv,
    PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply]

private theorem hOcspan : tOc ∈ affineSpan ℝ (Set.range ![tA, tB, tC]) := by
  have hBmem : tB ∈ affineSpan ℝ (Set.range ![tA, tB, tC]) :=
    mem_affineSpan ℝ (Set.mem_range_self 1)
  have hCmem : tC ∈ affineSpan ℝ (Set.range ![tA, tB, tC]) :=
    mem_affineSpan ℝ (Set.mem_range_self 2)
  have hline : line[ℝ, tB, tC] ≤ affineSpan ℝ (Set.range ![tA, tB, tC]) :=
    affineSpan_pair_le_of_mem_of_mem hBmem hCmem
  have hlm : AffineMap.lineMap tB tC (⅟2 : ℝ) ∈ line[ℝ, tB, tC] :=
    AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hmp : midpoint ℝ tB tC = AffineMap.lineMap tB tC (⅟2 : ℝ) := rfl
  rw [hmidBC, hmp]
  exact hline hlm

private theorem hdA : dist tA tOc = 5 / 2 := by
  have hsum : (∑ i, dist (tA i) (tOc i) ^ 2) = (5 / 2) ^ 2 := by
    rw [Fin.sum_univ_two]
    norm_num [tA, tOc, pt, Real.dist_eq, PiLp.toLp_apply]
  rw [EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private theorem hdB : dist tB tOc = 5 / 2 := by
  have hsum : (∑ i, dist (tB i) (tOc i) ^ 2) = (5 / 2) ^ 2 := by
    rw [Fin.sum_univ_two]
    norm_num [tB, tOc, pt, Real.dist_eq, PiLp.toLp_apply]
  rw [EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private theorem hdC : dist tC tOc = 5 / 2 := by
  have hsum : (∑ i, dist (tC i) (tOc i) ^ 2) = (5 / 2) ^ 2 := by
    rw [Fin.sum_univ_two]
    norm_num [tC, tOc, pt, Real.dist_eq, PiLp.toLp_apply]
  rw [EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]

private theorem hOcc : tOc = tri345.circumcenter := by
  apply tri345.eq_circumcenter_of_dist_eq hOcspan
  intro i
  fin_cases i
  · exact hdA
  · exact hdB
  · exact hdC

private theorem hR345 : (5 / 2 : ℝ) = tri345.circumradius := by
  apply tri345.eq_circumradius_of_dist_eq hOcspan
  intro i
  fin_cases i
  · exact hdA
  · exact hdB
  · exact hdC

private theorem hInt345 : tom.IsIntTangent tri345.circumsphere := by
  rw [Sphere.isIntTangent_iff_dist_center]
  have hcc : tri345.circumsphere.center = tOc := hOcc.symm
  have hrr : tri345.circumsphere.radius = 5 / 2 := hR345.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hcc, hrr]
    show dist (pt 2 2) (pt 2 (3 / 2)) = 5 / 2 - 2
    have hsum : (∑ i, dist ((pt 2 2 : Plane) i) ((pt 2 (3 / 2) : Plane) i) ^ 2) =
        (1 / 2) ^ 2 := by
      rw [Fin.sum_univ_two]
      norm_num [pt, Real.dist_eq, PiLp.toLp_apply]
    rw [EuclideanSpace.dist_eq, hsum, Real.sqrt_sq (by norm_num)]
    norm_num
  · show (0 : ℝ) ≤ 2
    norm_num
  · rw [hrr]
    norm_num

private theorem hmid : midpoint ℝ tX tY = pt 1 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [tX, tY, pt, midpoint_eq_smul_add, invOf_eq_inv,
    PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply]

example : tri345.incenter = pt 1 1 ∧ tB ≠ tX ∧ tC ≠ tY := by
  obtain ⟨hmain, huniq1, huniq2⟩ :=
    MathlibExt.Geometry.MixtilinearTouchChord.incenter_eq_midpoint_mixtilinear_touch_chord
      hDim345 tri345 tom tX tY (by norm_num [tom]) hXseg hYseg hXne hYne hXT hYT hInt345
  have hinc : tri345.incenter = pt 1 1 := by rw [hmain, hmid]
  refine ⟨hinc, ?_, ?_⟩
  · intro h
    have hmem := (huniq1 tB).mpr h
    rw [hinc, hpts0, hpts1] at hmem
    norm_num [tB, tA, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, vsub_eq_sub] at hmem
  · intro h
    have hmem := (huniq2 tC).mpr h
    rw [hinc, hpts0, hpts2] at hmem
    norm_num [tC, tA, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, vsub_eq_sub] at hmem

end MathlibExtTest.Geometry.MixtilinearTouchChord
