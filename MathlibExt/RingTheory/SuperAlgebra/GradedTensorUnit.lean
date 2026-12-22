/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.GradedTensor

/-! # The scalar unit of the native supercommutative graded tensor product -/

public section

noncomputable section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

local notation "S" => GradedAlgebra.trivialGrading R R

private def scalarGraded : S →ₐᵍ[R] 𝒜 where
  __ := Algebra.ofId R A
  map_mem := by
    intro i r hr
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · change algebraMap R A r ∈ 𝒜 0
      simpa only [Algebra.smul_def, mul_one] using
        (𝒜 0).smul_mem r (SetLike.one_mem_graded 𝒜)
    · have hz : r = 0 := by simpa [GradedAlgebra.trivialGrading] using hr
      subst r
      change algebraMap R A 0 ∈ 𝒜 1
      rw [map_zero]
      exact (𝒜 1).zero_mem

variable (hA : GradedAlgebra.IsSupercommutative 𝒜)

/-- Remove the left trivially graded scalar factor by the native graded lift of the scalar
inclusion and the identity. -/
def parityLeftUnitHom : grading S 𝒜 →ₐᵍ[R] 𝒜 :=
  parityLift S 𝒜 𝒜 hA (scalarGraded 𝒜) (GradedAlgHom.id R 𝒜)

/-- Remove the right trivially graded scalar factor by the native graded lift of the identity
and the scalar inclusion. -/
def parityRightUnitHom : grading 𝒜 S →ₐᵍ[R] 𝒜 :=
  parityLift 𝒜 S 𝒜 hA (GradedAlgHom.id R 𝒜) (scalarGraded 𝒜)

private theorem left_tmul (r : R) (a : A) :
    parityLeftUnitHom 𝒜 hA (r ᵍ⊗ₜ[R] a) = r • a := by
  unfold parityLeftUnitHom
  rw [parityLift_tmul]
  exact (Algebra.smul_def r a).symm

private theorem right_tmul (a : A) (r : R) :
    parityRightUnitHom 𝒜 hA (a ᵍ⊗ₜ[R] r) = r • a := by
  unfold parityRightUnitHom
  rw [parityLift_tmul, Algebra.smul_def]
  exact (Algebra.commutes r a).symm

/-- The left scalar unit equivalence for the native Koszul multiplication. Its inverse is
the original graded right inclusion. -/
def parityLeftUnit : (S ᵍ⊗[R] 𝒜) ≃ₐ[R] A := by
  refine AlgEquiv.ofAlgHom (parityLeftUnitHom 𝒜 hA).toAlgHom
    (parityIncludeRight S 𝒜).toAlgHom ?_ ?_
  · refine AlgHom.ext fun a ↦ ?_
    change parityLeftUnitHom 𝒜 hA ((1 : R) ᵍ⊗ₜ[R] a) = a
    rw [left_tmul, one_smul]
  · apply algHom_ext
    · exact Subsingleton.elim _ _
    · refine AlgHom.ext fun a ↦ ?_
      change ((1 : R) ᵍ⊗ₜ[R] parityLeftUnitHom 𝒜 hA ((1 : R) ᵍ⊗ₜ[R] a) :
        S ᵍ⊗[R] 𝒜) = (1 : R) ᵍ⊗ₜ[R] a
      rw [left_tmul, one_smul]

/-- The right scalar unit equivalence for the native Koszul multiplication. Its inverse is
the original graded left inclusion. -/
def parityRightUnit : (𝒜 ᵍ⊗[R] S) ≃ₐ[R] A := by
  refine AlgEquiv.ofAlgHom (parityRightUnitHom 𝒜 hA).toAlgHom
    (parityIncludeLeft 𝒜 S).toAlgHom ?_ ?_
  · refine AlgHom.ext fun a ↦ ?_
    change parityRightUnitHom 𝒜 hA (a ᵍ⊗ₜ[R] (1 : R)) = a
    rw [right_tmul, one_smul]
  · apply algHom_ext
    · refine AlgHom.ext fun a ↦ ?_
      change (parityRightUnitHom 𝒜 hA (a ᵍ⊗ₜ[R] (1 : R)) ᵍ⊗ₜ[R] (1 : R) :
        𝒜 ᵍ⊗[R] S) = a ᵍ⊗ₜ[R] (1 : R)
      rw [right_tmul, one_smul]
    · exact Subsingleton.elim _ _

/-- Removing the left scalar factor evaluates to the scalar action. -/
@[simp]
theorem parityLeftUnit_tmul (r : R) (a : A) :
    parityLeftUnit 𝒜 hA (r ᵍ⊗ₜ[R] a) = r • a := left_tmul 𝒜 hA r a

/-- Removing the right scalar factor evaluates to the scalar action. -/
@[simp]
theorem parityRightUnit_tmul (a : A) (r : R) :
    parityRightUnit 𝒜 hA (a ᵍ⊗ₜ[R] r) = r • a := right_tmul 𝒜 hA a r

/-- Inserting the left scalar unit is the original right inclusion. -/
@[simp]
theorem parityLeftUnit_symm_apply (a : A) :
    (parityLeftUnit 𝒜 hA).symm a = (1 : R) ᵍ⊗ₜ[R] a := by
  unfold parityLeftUnit
  rfl

/-- Inserting the right scalar unit is the original left inclusion. -/
@[simp]
theorem parityRightUnit_symm_apply (a : A) :
    (parityRightUnit 𝒜 hA).symm a = a ᵍ⊗ₜ[R] (1 : R) := by
  unfold parityRightUnit
  rfl

end GradedTensorProduct
