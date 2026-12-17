/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.DirectSum.InternalGrade
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Internal coordinate gradings of graded algebras

For a graded R-algebra A over a commutative semiring, the ranges of the homogeneous inclusions
into ⨁ i, A i are submodules for the R-action of the total algebra. Their summation map is an
isomorphism, the unit belongs to degree zero, and multiplication sends degrees i and j to
degree i + j. They therefore give an internal graded algebra.

If a graded A-module M is indexed by an I-set J, these algebra components act on the
coordinate submodules of ⨁ j, M j, sending degrees i and j to i +ᵥ j.

See Bourbaki, *Algebra*, Chapters II and III, for direct sums and graded algebras.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DirectSum

universe uR uI uA uJ uM

variable (R : Type uR) [CommSemiring R]
variable {I : Type uI} [DecidableEq I] [AddMonoid I]
variable (A : I → Type uA)
  [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
variable [DirectSum.GSemiring A] [DirectSum.GAlgebra R A]

/-- Let R be a commutative semiring, I an additive monoid with decidable equality, and A i a
family of R-semimodules forming a graded semiring and graded R-algebra. The coordinate
submodules internalGrade R I A form a graded algebra decomposition of the total R-algebra
⨁ i, A i. Its unit lies in degree 0, and multiplication sends the degree-i and degree-j
submodules into degree i + j. -/
noncomputable instance algebraInternalGradeGradedAlgebra :
    GradedAlgebra (internalGrade R I A) := by
  letI : DirectSum.Decomposition (internalGrade R I A) :=
    inferInstance
  letI : SetLike.GradedMonoid (internalGrade R I A) := {
    one_mem := by
      rw [mem_internalGrade_iff]
      exact ⟨GradedMonoid.GOne.one, (DirectSum.one_def A).symm⟩
    mul_mem := by
      intro i j x y hx hy
      rw [mem_internalGrade_iff] at hx hy ⊢
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨GradedMonoid.GMul.mul a b,
        (DirectSum.of_mul_of a b).symm⟩
  }
  exact GradedRing.mk


end DirectSum
