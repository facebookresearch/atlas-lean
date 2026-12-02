/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Sphere.Power

/-!
# Brahmagupta's theorem for orthodiagonal cyclic quadrilaterals

When two perpendicular chords meet strictly inside both, the perpendicular to a side through
that intersection contains the midpoint of the opposite side. The proof uses intersecting
chords: the two inner products along the diagonals, based at their intersection, are equal
because each is minus the corresponding product of chord lengths. Orthogonality kills the
mixed terms in the inner product with the side.

## References

* M Narasimha Murthy, [*Brahmagupta's Theorem*](https://publications.azimpremjiuniversity.edu.in/2129/),
  At Right Angles, November 2019, pp. 27–28.
* K. S. Kedlaya, [*Geometry Unbound*](https://kskedlaya.org/geometryunbound/gu-060118.pdf),
  version of 17 January 2006, §8.2, Problem 2 (the midpoint of any side).
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Brahmagupta's theorem.** Let `A`, `B`, `C`, `D` be cospherical in a real Euclidean affine
space, and let `M` lie strictly between `A` and `C` and strictly between `B` and `D`. If the
vectors of `AC` and `BD` are orthogonal, the midpoint of `AD` lies in the perpendicular to `BC`
through `M` (a line in the plane, a hyperplane in higher dimensions). Membership is expressed
by an inner product rather than by an angle at `M`.

Source: M Narasimha Murthy, *Brahmagupta's Theorem*, At Right Angles, November 2019, pp. 27–28. -/
theorem inner_midpoint_vsub_side_eq_zero_of_orthodiagonal {A B C D M : P}
    (hAC : Sbtw ℝ A M C) (hBD : Sbtw ℝ B M D) (hcyc : Cospherical ({A, B, C, D} : Set P))
    (horth : ⟪C -ᵥ A, D -ᵥ B⟫ = 0) :
    ⟪midpoint ℝ A D -ᵥ M, C -ᵥ B⟫ = 0 := by
  have hcyc' : Cospherical ({A, C, B, D} : Set P) := by
    rwa [Set.insert_comm C B]
  have hpower := mul_dist_eq_mul_dist_of_cospherical hcyc' hAC.wbtw.mem_affineSpan
    hBD.wbtw.mem_affineSpan
  have hdots : ⟪A -ᵥ M, C -ᵥ M⟫ = ⟪D -ᵥ M, B -ᵥ M⟫ := by
    rw [InnerProductGeometry.inner_eq_neg_mul_norm_of_angle_eq_pi hAC.angle₁₂₃_eq_pi,
      InnerProductGeometry.inner_eq_neg_mul_norm_of_angle_eq_pi hBD.symm.angle₁₂₃_eq_pi]
    simpa only [dist_eq_norm_vsub V, mul_comm ‖B -ᵥ M‖ ‖D -ᵥ M‖] using congrArg Neg.neg hpower
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hAC.wbtw.mem_affineSpan
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hBD.wbtw.mem_affineSpan
  have hA : A -ᵥ M = (-s) • (C -ᵥ A) := by
    rw [← hs, AffineMap.lineMap_apply, ← neg_vsub_eq_vsub_rev, vadd_vsub, neg_smul]
  have hB : B -ᵥ M = (-t) • (D -ᵥ B) := by
    rw [← ht, AffineMap.lineMap_apply, ← neg_vsub_eq_vsub_rev, vadd_vsub, neg_smul]
  have hC : C -ᵥ M = (1 - s) • (C -ᵥ A) := by
    rw [← vsub_add_vsub_cancel C A M, hA, sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  have hD : D -ᵥ M = (1 - t) • (D -ᵥ B) := by
    rw [← vsub_add_vsub_cancel D B M, hB, sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  have hAB : ⟪A -ᵥ M, B -ᵥ M⟫ = 0 := by
    simp [hA, hB, real_inner_smul_left, real_inner_smul_right, horth]
  have hDC : ⟪D -ᵥ M, C -ᵥ M⟫ = 0 := by
    rw [real_inner_comm]
    simp [hC, hD, real_inner_smul_left, real_inner_smul_right, horth]
  rw [midpoint_vsub, ← vsub_sub_vsub_cancel_right C B M]
  simp only [inner_add_left, real_inner_smul_left, inner_sub_right, hAB, hDC, hdots,
    mul_zero, add_zero, zero_add, sub_self]

end MathlibExt.Geometry.Euclidean
