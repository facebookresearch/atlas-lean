/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HomogeneousPlaneCycle
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Tests for equations of homogeneous plane cycles

A coordinate line taken with any positive weight has an equation, and the hypothesis that the
cycle is nonzero cannot be dropped.
-/

namespace MathlibExtTest.AlgebraicGeometry.HomogeneousPlaneCycle

open MvPolynomial UniqueFactorizationMonoid MathlibExt.AlgebraicGeometry.HomogeneousPlaneCycle

attribute [local instance] MvPolynomial.gradedAlgebra

variable [DecidableEq (Associates (MvPolynomial (Fin 3) ℂ))]

/-- Non-vacuity: a coordinate line `X i = 0` taken with any positive weight `n` satisfies the
hypotheses, so it has an equation whose factor `X i`, up to associates, is counted `n` times. -/
example (i : Fin 3) {n : ℕ} (hn : n ≠ 0) :
    ∃ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 ∧ F.IsHomogeneous F.totalDegree ∧
      0 < F.totalDegree ∧
      (factorization (Associates.mk F)).mapDomain
        (fun a => (Ideal.associatesEquivIsPrincipal _ a : Ideal (MvPolynomial (Fin 3) ℂ))) =
        Finsupp.single (Ideal.span {X i}) n := by
  refine exists_positive_degree_equation_of_homogeneous_cycle _
    (Finsupp.single_ne_zero.mpr hn) fun I hI => ?_
  rw [Finsupp.support_single _ hn, Finset.mem_singleton] at hI
  subst hI
  refine ⟨(Ideal.span_singleton_prime (X_ne_zero i)).mpr prime_X, ?_, ⟨X i, rfl⟩, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_ne_zero i
  · refine Ideal.homogeneous_span _ _ fun x hx => ⟨1, ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact isHomogeneous_X ℂ i

/-- The hypothesis `D ≠ 0` cannot be dropped: no nonzero polynomial of positive total degree has
the zero cycle as its prime-factor multiplicities, since a nonzero polynomial without prime
factors is a unit. -/
example :
    ¬ ∃ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 ∧ 0 < F.totalDegree ∧
      (factorization (Associates.mk F)).mapDomain
        (fun a => (Ideal.associatesEquivIsPrincipal _ a : Ideal (MvPolynomial (Fin 3) ℂ))) = 0 := by
  rintro ⟨F, hF, hdeg, h⟩
  have h0 : factorization (Associates.mk F) = 0 := by
    rw [← Finsupp.degree_eq_zero_iff, ← Finsupp.degree_mapDomain, h, map_zero]
  rw [factorization, AddEquivClass.map_eq_zero_iff,
    normalizedFactors_eq_zero_iff (Associates.mk_ne_zero.mpr hF), Associates.isUnit_mk] at h0
  obtain ⟨G, hG⟩ := h0.exists_right_inv
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp at hG
  have := totalDegree_mul_of_isDomain hF hG0
  rw [hG, totalDegree_one] at this
  omega

end MathlibExtTest.AlgebraicGeometry.HomogeneousPlaneCycle
