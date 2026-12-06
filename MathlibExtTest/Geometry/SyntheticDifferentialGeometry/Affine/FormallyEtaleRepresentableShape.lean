/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FormallyEtaleRepresentableShape

/-!
# Consumer tests for lifting maps from the complex affine locus

Complex conjugation followed by the scalar map into the reduced complex dual numbers
reconstructs the actual conjugate embedding into the complex dual numbers. The test
reads both coordinates of the image of `I` before applying the augmentation.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev A := CommAlgCat.of ℝ ℂ
private abbrev B := CommAlgCat.of ℝ (DualNumber ℂ)
private abbrev Bred := (reductionFunctor ℝ).obj B
private abbrev Y := uliftYoneda.{0}.obj (op A)

local instance : Algebra.FormallyEtale ℝ (A : Type) :=
  Algebra.FormallyEtale.of_isSeparable ℝ ℂ

private def aug : B ⟶ A := ofHom (TrivSqZeroExt.fstHom ℝ ℂ ℂ)

private theorem nilradical_sq : (nilradical B) ^ 2 = ⊥ := by
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro x hx y hy
  change x * y = 0
  have hx' : x.fst = 0 := IsReduced.eq_zero _ ((mem_nilradical.mp hx).map aug.hom)
  have hy' : y.fst = 0 := IsReduced.eq_zero _ ((mem_nilradical.mp hy).map aug.hom)
  apply TrivSqZeroExt.ext
  · change x.fst * y.fst = 0
    rw [hx', zero_mul]
  · change x.fst * y.snd + x.snd * y.fst = 0
    rw [hx', hy', zero_mul, mul_zero, zero_add]

private theorem nilradical_nilpotent : IsNilpotent (nilradical B) := ⟨2, nilradical_sq⟩

private def reducedConjugation : A ⟶ Bred :=
  ofHom ((IsScalarTower.toAlgHom ℝ ℂ (DualNumber ℂ ⧸ nilradical (DualNumber ℂ))).comp
    Complex.conjAe.toAlgHom)

private def reducedPoint : (infinitesimalShape.obj Y).obj (op (op B)) :=
  ULift.up reducedConjugation.op

private def explicitLift : A ⟶ B :=
  ofHom ((TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ).comp Complex.conjAe.toAlgHom)

private theorem quotient_explicitLift : explicitLift ≫ (reductionUnit ℝ).app B =
    reducedConjugation := by
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun _ ↦ rfl

private theorem lift_readback :
    (formallyEtaleShapeUnitEquiv A B nilradical_nilpotent).symm reducedPoint =
      ULift.up explicitLift.op := by
  apply (formallyEtaleShapeUnitEquiv A B nilradical_nilpotent).injective
  rw [Equiv.apply_symm_apply]
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  exact quotient_explicitLift.symm

example :
    let z := ((formallyEtaleShapeUnitEquiv A B nilradical_nilpotent).symm reducedPoint).down.unop
    (z Complex.I).fst = -Complex.I ∧ (z Complex.I).snd = 0 := by
  dsimp only
  rw [lift_readback]
  exact ⟨Complex.conj_I, rfl⟩

example : ((shapeUnit.app Y).app (op (op B)) (ULift.up explicitLift.op)) = reducedPoint := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  exact quotient_explicitLift

private theorem nilradical_complex : IsNilpotent (nilradical A) := by
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact nilradical_eq_bot_iff.mpr (inferInstance : IsReduced (A : Type))

example :
    Y.map aug.op.op ((formallyEtaleShapeUnitEquiv A B nilradical_nilpotent).symm reducedPoint) =
      (formallyEtaleShapeUnitEquiv A A nilradical_complex).symm
        ((infinitesimalShape.obj Y).map aug.op.op reducedPoint) :=
  formallyEtaleShapeUnitEquiv_symm_natural A aug nilradical_nilpotent
    nilradical_complex reducedPoint

/-- Reindexing the reconstructed dual-number section augments its explicit value at `I`. -/
example :
    let z := Y.map aug.op.op
      ((formallyEtaleShapeUnitEquiv A B nilradical_nilpotent).symm reducedPoint)
    z.down.unop Complex.I = -Complex.I := by
  dsimp only
  rw [lift_readback]
  change Complex.conjAe Complex.I = -Complex.I
  exact Complex.conj_I

private def conjugation : A ⟶ A := ofHom Complex.conjAe.toAlgHom

private theorem restricted_reducedPoint :
    (infinitesimalShape.obj Y).map aug.op.op reducedPoint =
      (shapeUnit.app Y).app (op (op A)) (ULift.up conjugation.op) := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  change reductionMap aug (Ideal.Quotient.mk (nilradical B)
      (TrivSqZeroExt.inl (Complex.conjAe z))) =
    Ideal.Quotient.mk (nilradical A) (Complex.conjAe z)
  exact reductionMap_mk aug (TrivSqZeroExt.inl (Complex.conjAe z))

/-- The independently restricted point is the quotient of conjugation, whose lift reads `-I`. -/
example :
    let z := (formallyEtaleShapeUnitEquiv A A nilradical_complex).symm
      ((infinitesimalShape.obj Y).map aug.op.op reducedPoint)
    z.down.unop Complex.I = -Complex.I := by
  dsimp only
  let e := formallyEtaleShapeUnitEquiv A A nilradical_complex
  have h : e.symm ((infinitesimalShape.obj Y).map aug.op.op reducedPoint) =
      ULift.up conjugation.op :=
    (congrArg e.symm restricted_reducedPoint).trans (e.symm_apply_apply _)
  rw [h]
  exact Complex.conj_I

example : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
