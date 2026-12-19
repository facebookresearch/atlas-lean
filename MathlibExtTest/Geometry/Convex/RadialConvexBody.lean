/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.RadialConvexBody
import Mathlib.Tactic

/-! # Asymmetric, translated, and zero-dimensional bodies -/

open Set Metric Filter
open scoped Topology Pointwise
open MathlibExt.Geometry.RadialConvexBody

namespace MathlibExtTest.RadialConvexBody

-- On [-1,2] the two rays are scaled differently: -1 goes to -1, but 2 goes to 1.
-- The forward distortion bound is 3 and the inverse bound is 8 with these radii.
example : ∃ e : ℝ ≃ₜ ℝ, e (-1) = -1 ∧ e (0 : ℝ) = 0 ∧ e 1 = 1/2 ∧ e.symm 1 = 2 ∧
    LipschitzWith 3 e ∧ LipschitzWith 8 e.symm := by
  let K := Set.Icc (-1 : ℝ) 2
  have hin : Metric.ball (0 : ℝ) 1 ⊆ K := by
    rw [Real.ball_eq_Ioo]; intro x hx; constructor <;> linarith [hx.1, hx.2]
  have hout : K ⊆ closedBall (0 : ℝ) 2 := by
    rw [Real.closedBall_eq_Icc]; intro x hx; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨e, f, _, _, _, cf, cb⟩ := radial_distortion (K := K) (convex_Icc ..) isClosed_Icc
    1 2 zero_lt_one (by norm_num) hin hout
  have nh : K ∈ 𝓝 (0 : ℝ) := mem_of_superset (ball_mem_nhds _ zero_lt_one) hin
  have tip (x : ℝ) (hx : x ∈ frontier K) : gauge K x = 1 :=
    (gauge_eq_one_iff_mem_frontier (convex_Icc ..) nh).mpr hx
  have neg : gauge K (-1) = 1 := tip _ (by norm_num [K, frontier_Icc])
  have pos : gauge K 2 = 1 := tip _ (by norm_num [K, frontier_Icc])
  have half : gauge K 1 = 1/2 := by
    have h := gauge_smul_of_nonneg (s := K) (by norm_num : (0 : ℝ) ≤ 1/2) (2 : ℝ)
    norm_num [smul_eq_mul, pos] at h; exact h
  have two : e 2 = 1 := by norm_num [f, pos, smul_eq_mul, Real.norm_eq_abs]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [f, neg, smul_eq_mul, Real.norm_eq_abs]
  · simp [f]
  · norm_num [f, half, smul_eq_mul]
  · exact e.symm_apply_eq.mpr two.symm
  · norm_num at cf; exact cf
  · norm_num at cb; exact cb

-- The simplex need not contain the origin: for any simplex, in any position, the ambient
-- map restricts to an actual homeomorphism of the two closed subspaces.
example {d : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Nonempty (s.closedInterior ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hc : Convex ℝ s.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]; exact convex_convexHull ..
  obtain ⟨e, h, _, _⟩ := simplex_body_to_ball hc s.isCompact_closedInterior s Subset.rfl
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

-- A zero-dimensional body still satisfies the conclusion: both boundary and sphere are empty.
example (p : EuclideanSpace ℝ (Fin 0)) : frontier ({p} : Set _) = ∅ := by
  let s := Affine.Simplex.mkOfPoint ℝ p
  have contained : s.closedInterior ⊆ {p} := by simp [s]
  obtain ⟨e, _, fr, _⟩ := simplex_body_to_ball (convex_singleton p) isCompact_singleton s contained
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h : e x ∈ Metric.sphere 0 1 := fr ▸ Set.mem_image_of_mem e hx
  have hz : e x = 0 := Subsingleton.elim _ _
  simp [hz] at h

end MathlibExtTest.RadialConvexBody
