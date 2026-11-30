/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.EuclideanPackingDensity

/-! Regression checks for the occupied region, covered fraction, and upper packing density. -/

noncomputable section

open Filter MathlibExt.Geometry MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "E" d => EuclideanSpace ℝ (Fin d)

private def singletonPacking (d : ℕ) : EuclideanPacking d where
  centers := {0}
  separation := 2
  separation_pos := by norm_num
  separated := Set.pairwise_singleton _ _

private lemma singleton_region (d : ℕ) :
    (singletonPacking d).occupiedRegion = ball (0 : E d) 1 := by
  ext x
  rw [EuclideanPacking.mem_occupiedRegion_iff]
  change (∃ c ∈ ({0} : Set (E d)), dist x c < (2 : ℝ) / 2) ↔ x ∈ ball (0 : E d) 1
  norm_num [Metric.mem_ball]

-- The midpoint of two permitted tangent balls is not occupied.
private def axis (t : ℝ) : E 1 := PiLp.single 2 (0 : Fin 1) t

private lemma dist_axis (s t : ℝ) : dist (axis s) (axis t) = |s - t| := by
  rw [axis, axis, PiLp.dist_single_same, Real.dist_eq]

private def tangentPacking : EuclideanPacking 1 where
  centers := {axis 0, axis 2}
  separation := 2
  separation_pos := by norm_num
  separated := by
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · have hy' : y = axis 2 := by simpa [hxy.symm] using hy
      subst y
      norm_num [dist_axis]
    · have hx' : x = axis 2 := by simpa using hx
      subst x
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · norm_num [dist_axis]
      · exact (hxy (Set.mem_singleton_iff.mp hy).symm).elim

example : axis 1 ∉ tangentPacking.occupiedRegion := by
  rw [tangentPacking.mem_occupiedRegion_iff]
  change ¬ ∃ c ∈ ({axis 0, axis 2} : Set (E 1)), dist (axis 1) c < (2 : ℝ) / 2
  rintro ⟨c, hc, hdist⟩
  rcases Set.mem_insert_iff.mp hc with rfl | hc
  · norm_num [dist_axis] at hdist
  · rw [Set.mem_singleton_iff.mp hc] at hdist
    norm_num [dist_axis] at hdist

-- Centers at distance one cannot be used with separation two.
example : ¬ ∃ P : EuclideanPacking 1, P.centers = {axis 0, axis 1} ∧ P.separation = 2 := by
  rintro ⟨P, hcenters, hsep⟩
  have hne : axis 0 ≠ axis 1 := by
    intro heq
    have hd := dist_axis 0 1
    norm_num [heq] at hd
  have h := P.separated (x := axis 0) (y := axis 1)
    (by simp [hcenters]) (by simp [hcenters]) hne
  norm_num [hsep, dist_axis] at h

-- For R ≥ 1 the interval of radius one has length 2, while the observation
-- interval has length 2R. Use the volume scaling law to cancel the unit volume.
private lemma singleton_line_fraction {R : ℝ} (hR : 1 ≤ R) :
    (singletonPacking 1).densityAtRadius R = (ENNReal.ofReal R)⁻¹ := by
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hvol := (singletonPacking 1).densityAtRadius_mul_volume_ball hpos
  rw [singleton_region, inter_eq_left.mpr (ball_subset_ball hR)] at hvol
  have hnonzero := (Metric.measure_ball_pos volume (0 : E 1) hpos).ne'
  apply (ENNReal.mul_left_inj hnonzero measure_ball_ne_top).mp
  rw [hvol, Measure.addHaar_ball_of_pos volume (0 : E 1) hpos]
  simp only [finrank_euclideanSpace_fin, pow_one, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]

example : (singletonPacking 1).densityAtRadius 2 = 1 / 2 := by
  rw [singleton_line_fraction (by norm_num : (1 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, one_div]

-- A smaller observation ball is entirely occupied: the numerator must clip to it.
example : (singletonPacking 1).densityAtRadius (1 / 2) = 1 := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have h := (singletonPacking 1).densityAtRadius_mul_volume_ball hR
  rw [singleton_region, inter_eq_right.mpr (ball_subset_ball (by norm_num))] at h
  exact (ENNReal.mul_left_inj (Metric.measure_ball_pos volume (0 : E 1) hR).ne'
    measure_ball_ne_top).mp (h.trans (one_mul _).symm)

example : (singletonPacking 1).densityAtRadius 0 = 0 :=
  (singletonPacking 1).densityAtRadius_of_nonpos le_rfl

example : (singletonPacking 1).upperDensity = 0 := by
  apply (singletonPacking 1).upperDensity_eq_of_tendsto
  have h : Tendsto (fun R : ℝ ↦ (ENNReal.ofReal R)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top] using tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
  exact h.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hR ↦
    (singleton_line_fraction hR).symm)

private def emptyPacking : EuclideanPacking 1 where
  centers := ∅
  separation := 2
  separation_pos := by norm_num
  separated := Set.pairwise_empty _

example : emptyPacking.upperDensity = 0 := by
  apply emptyPacking.upperDensity_eq_of_tendsto
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
  have hempty : emptyPacking.occupiedRegion = ∅ := by
    ext x
    rw [emptyPacking.mem_occupiedRegion_iff]
    change (∃ c ∈ (∅ : Set (E 1)), dist x c < (2 : ℝ) / 2) ↔ x ∈ (∅ : Set (E 1))
    simp
  have h := emptyPacking.densityAtRadius_mul_volume_ball hR
  rw [hempty, empty_inter, measure_empty] at h
  exact ((mul_eq_zero.mp h).resolve_right (Metric.measure_ball_pos volume (0 : E 1) hR).ne').symm

private lemma singleton_zero_dim_fraction {R : ℝ} (hR : 0 < R) :
    (singletonPacking 0).densityAtRadius R = 1 := by
  have h := (singletonPacking 0).densityAtRadius_mul_volume_ball hR
  have hball (r : ℝ) (hr : 0 < r) : ball (0 : E 0) r = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    simpa [hx, mem_ball] using hr
  rw [singleton_region, hball 1 one_pos, univ_inter] at h
  exact (ENNReal.mul_left_inj (Metric.measure_ball_pos volume (0 : E 0) hR).ne'
    measure_ball_ne_top).mp (h.trans (one_mul _).symm)

-- The nonempty zero-dimensional packing covers the entire observation ball.
-- Its density forces the dimension-wise supremum to be one, not zero.
example : euclideanPackingDensity 0 = 1 := by
  have h : (singletonPacking 0).upperDensity = 1 := by
    apply (singletonPacking 0).upperDensity_eq_of_tendsto
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦
      (singleton_zero_dim_fraction hR).symm)
  apply le_antisymm (euclideanPackingDensity_le_iff.mpr fun P ↦ P.upperDensity_le_one)
  rw [← h]
  exact (singletonPacking 0).upperDensity_le_euclideanPackingDensity
