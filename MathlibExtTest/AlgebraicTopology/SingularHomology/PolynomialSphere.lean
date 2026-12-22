/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.PolynomialSphere

open AlgebraicTopology CategoryTheory Polynomial ComplexPlaneDegree
open scoped Polynomial OnePoint
noncomputable section
namespace PolynomialSphereTest

private def cubic : ℂ[X] := (X - C 1) ^ 2 * (X - C (-2)) + C 7

private lemma deg : cubic.natDegree = 3 := by
  unfold cubic; rw [natDegree_add_C, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _), natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]

private lemma level : cubic - C 7 = (X - C 1) ^ 2 * (X - C (-2)) := add_sub_cancel_right ..

-- The same nonzero value has two preimages with different local degrees. Neither the
-- number of distinct points in this fiber nor either local degree is the global degree.
example : HasLocalDegree ⟨cubic.eval, cubic.continuous⟩ 1 7 2 ∧
    HasLocalDegree ⟨cubic.eval, cubic.continuous⟩ (-2) 7 1 ∧
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 2 (sphereMap cubic) = 3 • 𝟙 _ := by
  have nz : (X - C (1 : ℂ)) ^ 2 * (X - C (-2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  have ne : cubic ≠ C 7 := sub_ne_zero.mp (level ▸ nz)
  have l := local_multiplicity cubic 1 7 (by simp [cubic]) ne
  have r := local_multiplicity cubic (-2) 7 (by simp [cubic]) ne
  rw [level, rootMultiplicity_mul nz, rootMultiplicity_X_sub_C_pow, rootMultiplicity_X_sub_C] at l
  have other : ¬ IsRoot ((X - C (1 : ℂ)) ^ 2) (-2) := by norm_num [IsRoot]
  rw [level, rootMultiplicity_mul nz, rootMultiplicity_eq_zero other,
    rootMultiplicity_X_sub_C_self, zero_add] at r
  have diff : (1 : ℂ) ≠ -2 := by norm_num
  exact ⟨by simpa [diff] using l, r, by simpa [deg] using sphere_degree cubic⟩

-- Constant polynomials extend by finite constants, not by a discontinuous jump at infinity.
example (b : ℂ) : compactify (C b) ∞ = (b : OnePoint ℂ) ∧
    reducedSphereDegreeEndomorphism (AddCommGrpCat.of ℤ) 2 (sphereMap (C b)) = 0 :=
  ⟨compactify_const _ _, by simp [sphere_degree]⟩

end PolynomialSphereTest
end
