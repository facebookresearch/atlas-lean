/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FiniteDimensionalReducedAffineShape

/-!
# Consumer tests with real and complex factors

A mixed real–complex point of the reduction of `DualNumber ℝ × ℂ` selects the real
scalar and complex conjugation. Its reconstructed point reads `7` on the real scalar
coordinate and `-I` on the complex coordinate. The nilpotent factor remains a genuine
obstruction for the representable of the nonreduced algebra itself.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev A := CommAlgCat.of ℝ (ℝ × ℂ)
private abbrev B := CommAlgCat.of ℝ (DualNumber ℝ × ℂ)
private abbrev Bred := (reductionFunctor ℝ).obj B
private abbrev U : Locusᵒᵖ := op (op B)
private abbrev Y := uliftYoneda.{0}.obj (op A)
private abbrev Z := uliftYoneda.{0}.obj (op B)
private abbrev eps : DualNumber ℝ := DualNumber.eps
private abbrev q := (reductionUnit ℝ).app B

private def augmentation : B ⟶ A := ofHom
  ((TrivSqZeroExt.fstHom ℝ ℝ ℝ).prodMap (AlgHom.id ℝ ℂ))

private def inclusion : A ⟶ B := ofHom
  ((TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).prodMap (AlgHom.id ℝ ℂ))

private theorem scalar_projection_class (b : B) : q (inclusion (augmentation b)) = q b := by
  apply Ideal.Quotient.eq.mpr
  apply mem_nilradical.mpr
  refine ⟨2, Prod.ext ?_ ?_⟩
  · let d : DualNumber ℝ := TrivSqZeroExt.inl b.1.fst - b.1
    have hd : d.fst = 0 := sub_self _
    change d ^ 2 = 0
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · change d.fst * d.fst = 0
      rw [hd, zero_mul]
    · change d.fst * d.snd + d.snd * d.fst = 0
      rw [hd, zero_mul, mul_zero, zero_add]
  · change (b.2 - b.2) ^ 2 = 0
    rw [sub_self, zero_pow (by decide)]

private def mixedReduction : Bred ≅ A where
  hom := reductionLift augmentation
  inv := inclusion ≫ q
  hom_inv_id := by
    apply CommAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    exact AlgHom.ext scalar_projection_class
  inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)

private def changeComplex : A ⟶ A := ofHom
  ((AlgHom.id ℝ ℝ).prodMap Complex.conjAe.toAlgHom)

private def reducedPoint : (infinitesimalShape.obj Y).obj U :=
  ULift.up (changeComplex ≫ mixedReduction.inv).op

private def explicitLift : A ⟶ B := ofHom
  ((TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).prodMap Complex.conjAe.toAlgHom)

private theorem shape_explicitLift :
    (shapeUnit.app Y).app U (ULift.up explicitLift.op) = reducedPoint := by
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun _ ↦ rfl

private abbrev comparison := finiteDimensionalReducedShapeUnitIso.{0} A

example :
    let z := (comparison.inv.app U reducedPoint).down.unop (7, Complex.I)
    z.1.fst = 7 ∧ z.1.snd = 0 ∧ z.2 = -Complex.I := by
  have h := congrArg (fun k : Y ⟶ Y ↦ k.app U (ULift.up explicitLift.op)) comparison.hom_inv_id
  change comparison.inv.app U ((shapeUnit.app Y).app U (ULift.up explicitLift.op)) = _ at h
  rw [shape_explicitLift] at h
  dsimp only
  rw [h]
  exact ⟨rfl, rfl, Complex.conj_I⟩

example : ¬ IsIso (shapeUnit.app Z) := by
  intro h
  let := h
  have hinj := ((isIso_iff_bijective _).mp (inferInstance :
    IsIso ((shapeUnit.app Z).app U))).1
  have heq : (shapeUnit.app Z).app U (ULift.up (𝟙 B).op) =
      (shapeUnit.app Z).app U (ULift.up (augmentation ≫ inclusion).op) := by
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    exact CommAlgCat.hom_ext (AlgHom.ext fun b ↦ (scalar_projection_class b).symm)
  have hval := congrArg (fun x : Z.obj U ↦ (x.down.unop (eps, 0)).1.snd) (hinj heq)
  exact one_ne_zero hval
