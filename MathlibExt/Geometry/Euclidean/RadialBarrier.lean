/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial geometry of spherical barriers

The level sets of the squared norm are round spheres. Restricting a sphere to a cap preserves
its distance from a point whenever the radial projection belongs to the cap.
-/

@[expose] public section

namespace EuclideanGeometry

open Module Metric
open scoped Gradient

/-- In a finite-dimensional real inner product space of dimension `d`, the level set of the
squared norm through a nonzero point `p` has outward mean curvature `(d - 1) / ‖p‖`, with mean
curvature the sum (not the average) of the principal curvatures.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, discussion before Theorem 1.6;
computed here with the level-set trace convention. -/
theorem levelSetMeanCurvature_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : E} (hp : p ≠ 0) :
    levelSetMeanCurvature (fun x : E => ‖x‖ ^ 2) p = (finrank ℝ E - 1) / ‖p‖ := by
  have hg : ∇ (fun x : E => ‖x‖ ^ 2) p = (2 : ℝ) • p := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasStrictFDerivAt_norm_sq p).hasFDerivAt using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hb (i) : inner ℝ (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = 1 := by
    simp [(stdOrthonormalBasis ℝ E).orthonormal.1 i]
  have hn := norm_ne_zero_iff.mpr hp
  rw [levelSetMeanCurvature, hg]
  simp only [fderiv_fderiv_norm_sq_apply, hb, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, real_inner_self_eq_norm_sq, norm_smul]
  norm_num [Real.norm_eq_abs] <;> field_simp <;> ring

/-- In any real normed vector space, suppose `x ≠ 0` and every point of `S` has norm `r`.
If the radial projection `(r / ‖x‖) • x` belongs to `S`, then the distance from `x` to `S`
is `|‖x‖ - r|`. No closedness of `S` is required.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §2.3, equation (24);
the normed-space formulation is derived here by radial projection. -/
theorem infDist_of_radialProjection_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {r : ℝ} {x : E} (hx : x ≠ 0) (hS : ∀ y ∈ S, ‖y‖ = r)
    (hproj : (r / ‖x‖) • x ∈ S) : infDist x S = |‖x‖ - r| := by
  have hn := norm_ne_zero_iff.mpr hx
  apply le_antisymm
  · refine (infDist_le_dist_of_mem hproj).trans_eq ?_
    have heq : x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
    calc
      _ = |(1 - r / ‖x‖) * ‖x‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      _ = _ := by congr 1; field_simp
  · apply (le_infDist ⟨_, hproj⟩).2
    intro y hy
    rw [← hS y hy, dist_eq_norm]
    exact abs_norm_sub_norm_le x y

end EuclideanGeometry
