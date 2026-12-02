/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler's inequality for simplices

The circumradius of a positive-dimensional Euclidean simplex is at least its dimension times
its inradius. The proof takes the image of the circumsphere under the centroid homothety sending
vertices to opposite facet centroids, then uses the height-normalized signed distances to the
facets. Equality holds for a regular simplex.

## References

* Y. D. Wu and Z. H. Zhang, *On the circumradius of a special class of n-simplices*,
  [arXiv:1007.1602v2](https://arxiv.org/abs/1007.1602v2), inequality (1.1), states the bound.
* S. Yang and S. Cheng, *Inequalities for inscribed simplex and applications*, JIPAM 7(5)
  (2006), Art. 165, Corollary 1.2 and (1.3), give the bound and regular equality.
-/

open EuclideanGeometry InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

variable {n : ℕ} [NeZero n] (s : Simplex ℝ P n)

private theorem inradius_eq_inv_sum_inv_height :
    s.inradius = (∑ i, (s.height i)⁻¹)⁻¹ := by
  have h := s.sum_excenterWeightsUnnorm_empty_pos
  simp only [excenterWeightsUnnorm_empty_apply] at h
  simpa [excenterWeightsUnnorm_empty_apply, abs_of_pos (inv_pos.mpr h)] using
    s.inradius_eq_abs_inv_sum

private theorem signedInfDist_div_height_sum {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    ∑ i, s.signedInfDist i p / s.height i = 1 := by
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
  calc
    _ = ∑ i, w i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [s.signedInfDist_affineCombination i hw, ← dist_eq_norm_vsub V]
      change w i * s.height i / s.height i = w i
      exact mul_div_cancel_right₀ _ (s.height_pos i).ne'
    _ = 1 := hw

private theorem inradius_le_of_signedInfDist_le {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) {t : ℝ}
    (ht : ∀ i, s.signedInfDist i p ≤ t) : s.inradius ≤ t := by
  have hpos := s.sum_excenterWeightsUnnorm_empty_pos
  simp only [excenterWeightsUnnorm_empty_apply] at hpos
  rw [s.inradius_eq_inv_sum_inv_height, inv_eq_one_div, div_le_iff₀ hpos,
    Finset.mul_sum, ← s.signedInfDist_div_height_sum hp]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (ht i) (inv_nonneg.mpr (s.height_pos i).le)

private theorem signedInfDist_le_dist_faceOppositeCentroid {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) (i : Fin (n + 1)) :
    s.signedInfDist i p ≤ dist p (s.faceOppositeCentroid i) := by
  refine (le_abs_self _).trans ?_
  rw [s.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i hp, orthogonalProjectionSpan,
    dist_orthogonalProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem (s.faceOppositeCentroid_mem_affineSpan_face i)

private theorem homothety_centroid_point (i : Fin (n + 1)) :
    AffineMap.homothety s.centroid (-(n : ℝ)⁻¹) (s.points i) = s.faceOppositeCentroid i := by
  rw [AffineMap.homothety_apply, neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev,
    ← s.faceOppositeCentroid_vsub_centroid_eq_smul_vsub i, vsub_vadd]

private theorem dist_homothety_circumcenter (i : Fin (n + 1)) :
    dist (AffineMap.homothety s.centroid (-(n : ℝ)⁻¹) s.circumcenter)
      (s.faceOppositeCentroid i) = s.circumradius / (n : ℝ) := by
  rw [← s.homothety_centroid_point i,
    AffineMap.homothety_apply, AffineMap.homothety_apply, dist_eq_norm_vsub V,
    vadd_vsub_vadd_cancel_right, ← smul_sub, vsub_sub_vsub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
    ← dist_eq_norm_vsub V, dist_comm, s.dist_circumcenter_eq_circumradius]
  ring

/-- **Euler's inequality for simplices.** The circumradius of a positive-dimensional simplex in
real Euclidean affine space is at least its dimension times its inradius. The radii are taken
in the simplex's own affine span; the ambient dimension need not equal the simplex dimension. -/
public theorem mul_inradius_le_circumradius : (n : ℝ) * s.inradius ≤ s.circumradius := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let f := AffineMap.homothety s.centroid (-(n : ℝ)⁻¹)
  have hf : f s.circumcenter ∈ affineSpan ℝ (Set.range s.points) :=
    AffineMap.homothety_mem s.centroid_mem_affineSpan _ s.circumcenter_mem_affineSpan
  have hr : s.inradius ≤ s.circumradius / (n : ℝ) :=
    s.inradius_le_of_signedInfDist_le hf fun i ↦
      (s.signedInfDist_le_dist_faceOppositeCentroid hf i).trans_eq
        (s.dist_homothety_circumcenter i)
  simpa [mul_comm] using (le_div_iff₀ hn).mp hr

-- A common edge length makes the sum of squared vertex distances independent of the vertex.
private theorem centroid_eq_circumcenter_of_equilateral {m : ℕ} (t : Simplex ℝ P m)
    (ht : t.Equilateral) : t.centroid = t.circumcenter := by
  classical
  obtain ⟨d, hd⟩ := ht
  have hzero : ∑ j, (t.points j -ᵥ t.centroid : V) = 0 := by
    have h := t.centroid_vsub_eq t.centroid
    rw [vsub_self] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (by positivity))
  have hvar (p : P) : (∑ j, dist (t.points j) p ^ 2) =
      (∑ j, dist (t.points j) t.centroid ^ 2) + (m + 1 : ℝ) * dist t.centroid p ^ 2 := by
    have hp (j : Fin (m + 1)) : dist (t.points j) p ^ 2 =
        dist (t.points j) t.centroid ^ 2 + 2 * ⟪t.points j -ᵥ t.centroid, t.centroid -ᵥ p⟫ +
          dist t.centroid p ^ 2 := by
      rw [dist_eq_norm_vsub V (t.points j) p, dist_eq_norm_vsub V (t.points j) t.centroid,
        dist_eq_norm_vsub V t.centroid p, ← vsub_add_vsub_cancel (t.points j) t.centroid p,
        norm_add_sq_real]
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hzero, inner_zero_left,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have hsum (i : Fin (m + 1)) : (∑ j, dist (t.points j) (t.points i) ^ 2) = (m : ℝ) * d ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    calc
      _ = ∑ j ∈ Finset.univ.erase i, d ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hd j i (Finset.ne_of_mem_erase hj)]
      _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul]
  refine t.eq_circumcenter_of_dist_eq t.centroid_mem_affineSpan
    (r := dist (t.points 0) t.centroid) fun i ↦ ?_
  have hEq : (m + 1 : ℝ) * dist t.centroid (t.points i) ^ 2 =
      (m + 1 : ℝ) * dist t.centroid (t.points 0) ^ 2 := by
    linarith [hvar (t.points i), hvar (t.points 0), hsum i, hsum 0]
  rw [dist_comm (t.points i) t.centroid, dist_comm (t.points 0) t.centroid]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (mul_left_cancel₀ (by positivity) hEq)

private theorem altitudeFoot_eq_faceOppositeCentroid_of_equilateral (h : s.Equilateral)
    (i : Fin (n + 1)) : s.altitudeFoot i = s.faceOppositeCentroid i := by
  obtain ⟨d, hd⟩ := h
  have hface : (s.faceOpposite i).Equilateral := by
    refine ⟨d, fun j k hjk ↦ ?_⟩
    rw [s.faceOpposite_point_eq_point_succAbove, s.faceOpposite_point_eq_point_succAbove]
    exact hd _ _ fun e ↦ hjk ((Fin.cast_inj _).mp (Fin.succAbove_right_injective e))
  change ((s.faceOpposite i).orthogonalProjectionSpan (s.points i) : P) =
    (s.faceOpposite i).centroid
  rw [centroid_eq_circumcenter_of_equilateral _ hface]
  apply (s.faceOpposite i).orthogonalProjection_eq_circumcenter_of_dist_eq (r := d)
  intro j
  rw [s.faceOpposite_point_eq_point_succAbove]
  exact hd _ _ (Fin.succAbove_ne _ _)

/-- **Equality in Euler's inequality for a regular simplex.** In a positive-dimensional
regular simplex in real Euclidean affine space, the circumradius equals the dimension times
the inradius. -/
public theorem circumradius_eq_mul_inradius_of_equilateral (h : s.Equilateral) :
    s.circumradius = (n : ℝ) * s.inradius := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hG := centroid_eq_circumcenter_of_equilateral s h
  have hHeight (i : Fin (n + 1)) :
      s.height i = (n + 1 : ℝ) * (s.circumradius / (n : ℝ)) := by
    have hi := s.dist_homothety_circumcenter i
    rw [← hG, AffineMap.homothety_apply_same] at hi
    rw [height, s.altitudeFoot_eq_faceOppositeCentroid_of_equilateral h i,
      dist_eq_norm_vsub V, s.point_vsub_faceOppositeCentroid_eq_smul_vsub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm_vsub V, hi]
  have hR : 0 < s.circumradius := by
    have h0 := s.height_pos 0
    rw [hHeight] at h0
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg hneg hn.le))) h0
  have hr : s.inradius = s.circumradius / (n : ℝ) := by
    rw [s.inradius_eq_inv_sum_inv_height]
    simp_rw [hHeight]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hn.ne', hR.ne']
  rw [hr, mul_div_cancel₀ _ hn.ne']

end Affine.Simplex
