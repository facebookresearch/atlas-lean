/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieComplexMap
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Actual coefficient CE transport under Lie and coefficient equivalences

A native Lie equivalence and an equivariant linear coefficient
equivalence earn mutually inverse maps of the actual CE coefficient
complexes. The inverse equivariance equation follows from the two
input equivalences. Native homology then supplies the actual homology
isomorphism in every degree, with no output complex or homology model
as a premise and no flatness requirement.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L L' : Type v} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
variable {M N : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
variable (f : L ≃ₗ⁅R⁆ L') (g : M ≃ₗ[R] N)
variable (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)

/-- Inverse coefficient transport is equivariant for the inverse native Lie equivalence. -/
theorem inverse_equivariance (x : L') (n : N) :
    g.symm ⁅x, n⁆ = ⁅f.symm x, g.symm n⁆ := by
  apply g.injective
  rw [LinearEquiv.apply_symm_apply, h, LieEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Actual native Lie and coefficient input equivalences earn the coefficient CE complex isomorphism. -/
def complexIso : coefficientComplex R L M ≅ coefficientComplex R L' N where
  hom := complexMap R f.toLieHom g.toLinearMap h
  inv := complexMap R f.symm.toLieHom g.symm.toLinearMap (inverse_equivariance R f g h)
  hom_inv_id := by
    rw [complexMap_comp]
    have hf : f.symm.toLieHom.comp f.toLieHom = (LieHom.id : L →ₗ⁅R⁆ L) := by
      ext x
      exact f.symm_apply_apply x
    have hg : g.symm.toLinearMap.comp g.toLinearMap = (LinearMap.id : M →ₗ[R] M) := by
      ext m
      exact g.symm_apply_apply m
    rw [hf, hg, complexMap_id]
  inv_hom_id := by
    rw [complexMap_comp]
    have hf : f.toLieHom.comp f.symm.toLieHom = (LieHom.id : L' →ₗ⁅R⁆ L') := by
      ext x
      exact f.apply_symm_apply x
    have hg : g.toLinearMap.comp g.symm.toLinearMap = (LinearMap.id : N →ₗ[R] N) := by
      ext n
      exact g.apply_symm_apply n
    rw [hf, hg, complexMap_id]

/-- The earned coefficient complex isomorphism induces the actual native homology isomorphism. -/
def homologyIso (n : ℕ) : (coefficientComplex R L M).homology n ≅
    (coefficientComplex R L' N).homology n :=
  HomologicalComplex.homologyMapIso (complexIso R f g h) n

end ChevalleyEilenberg.CoefficientLieMap
