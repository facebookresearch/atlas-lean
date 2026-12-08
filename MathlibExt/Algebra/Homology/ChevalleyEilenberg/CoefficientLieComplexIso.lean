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
# Coefficient complex isomorphisms under Lie and coefficient equivalences

A Lie equivalence and an equivariant linear coefficient equivalence induce an isomorphism of
Chevalley–Eilenberg coefficient complexes. Their inverses satisfy the corresponding equivariance
equation. The complex isomorphism induces an isomorphism on homology in every degree, without a
flatness assumption.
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

/-- The inverse coefficient equivalence is equivariant along the inverse Lie equivalence. -/
theorem inverse_equivariance (x : L') (n : N) :
    g.symm ⁅x, n⁆ = ⁅f.symm x, g.symm n⁆ := by
  apply g.injective
  rw [LinearEquiv.apply_symm_apply, h, LieEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The coefficient complex isomorphism induced by equivariant Lie and coefficient equivalences. -/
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

/-- The homology isomorphism induced by the coefficient complex isomorphism. -/
def homologyIso (n : ℕ) : (coefficientComplex R L M).homology n ≅
    (coefficientComplex R L' N).homology n :=
  HomologicalComplex.homologyMapIso (complexIso R f g h) n

end ChevalleyEilenberg.CoefficientLieMap
