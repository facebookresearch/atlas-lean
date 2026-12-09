/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumExternalScalarExtension
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumExternalScalarExtension
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
Both directions of the scalar-extension comparison are evaluated before and after
reindexing by the Boolean flip. The polynomial point and the point on its scalar
extension have separately specified generator values.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumExternalScalarExtensionTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj Algebra.TensorProduct.rightAlgebra

private abbrev OriginalPoint := PointHom restrictedScalars W Bool
private abbrev ExtendedPoint := PointHom scalars (W ⊗[ℤ] L) Bool

private def flipStage : Bool ⟶ Bool := ↾Bool.not

private abbrev moveOriginal (p : OriginalPoint) : OriginalPoint :=
  (presheaf restrictedScalars W).map flipStage.op p

private abbrev moveExtended (p : ExtendedPoint) : ExtendedPoint :=
  (presheaf scalars (W ⊗[ℤ] L)).map flipStage.op p

private abbrev extendPoint (p : OriginalPoint) : ExtendedPoint := comparison.hom.app (op Bool) p
private abbrev restrictPoint (p : ExtendedPoint) : OriginalPoint := comparison.inv.app (op Bool) p

private theorem moveOriginal_at (p : OriginalPoint) (a : W) (t : Bool) :
    (moveOriginal p a) t = (p a) (!t) :=
  ConcreteCategory.congr_hom (presheaf_map_apply restrictedScalars flipStage p a) t

private theorem moveExtended_at (p : ExtendedPoint) (a : W ⊗[ℤ] L) (t : Bool) :
    (moveExtended p a) t = (p a) (!t) :=
  ConcreteCategory.congr_hom (presheaf_map_apply scalars flipStage p a) t

private theorem extend_at (p : OriginalPoint) (a : W) (c : L) (t : Bool) :
    (extendPoint p (a ⊗ₜ[ℤ] c)) t = c * (p a) t :=
  ConcreteCategory.congr_hom (externalScalarPointEquiv_tmul scalars W Bool p a c) t

private theorem restrict_at (p : ExtendedPoint) (a : W) (t : Bool) :
    (restrictPoint p a) t = (p (a ⊗ₜ[ℤ] (1 : L))) t := rfl

private def pointFrom (v : Bool → Bool → L) : OriginalPoint :=
  letI := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  MvPolynomial.aeval (fun i ↦ ↾v i)

private theorem pointFrom_X (v : Bool → Bool → L) (i : Bool) :
    pointFrom v (MvPolynomial.X i) = ↾v i := by
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  exact MvPolynomial.aeval_X (fun j ↦ ↾v j) i

private def sourceValue (i t : Bool) : L :=
  if i then (if t then 1 else 2) else (if t then 4 else 1)

private def targetValue (i t : Bool) : L :=
  if i then (if t then 2 else 5) else (if t then 6 else 3)

private abbrev sourcePoint := pointFrom sourceValue

private def targetPoint : ExtendedPoint := by
  let := PolynomialLocus.scalarAlgebra L scalars Bool
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let := stageTower (k := ℤ)
  exact (Algebra.TensorProduct.lift (Algebra.ofId L (Bool ⟶ L)) (pointFrom targetValue)
    (fun _ _ ↦ Commute.all _ _)).comp (Algebra.TensorProduct.commRight ℤ L W).symm.toAlgHom

private theorem target_at (i t : Bool) :
    (targetPoint (MvPolynomial.X i ⊗ₜ[ℤ] (1 : L))) t = targetValue i t := by
  let := PolynomialLocus.scalarAlgebra L scalars Bool
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let := stageTower (k := ℤ)
  have h : targetPoint (MvPolynomial.X i ⊗ₜ[ℤ] (1 : L)) = ↾targetValue i := by
    unfold targetPoint
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.commRight_symm_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, pointFrom_X]
  exact ConcreteCategory.congr_hom h t

private def readExtended (p : ExtendedPoint) : L × L × L × L :=
  ((p (MvPolynomial.X false ⊗ₜ[ℤ] (3 : L))) false,
    (p (MvPolynomial.X false ⊗ₜ[ℤ] (3 : L))) true,
    (p (MvPolynomial.X true ⊗ₜ[ℤ] (2 : L))) false,
    (p (MvPolynomial.X true ⊗ₜ[ℤ] (2 : L))) true)

private def readOriginal (p : OriginalPoint) : L × L × L × L :=
  ((p (MvPolynomial.X false)) false, (p (MvPolynomial.X false)) true,
    (p (MvPolynomial.X true)) false, (p (MvPolynomial.X true)) true)

example : readExtended (extendPoint (moveOriginal sourcePoint)) = (5, 3, 2, 4) := by
  simp only [readExtended, extend_at, moveOriginal_at, pointFrom_X]
  decide

example : readExtended (moveExtended (extendPoint sourcePoint)) = (5, 3, 2, 4) := by
  simp only [readExtended, moveExtended_at, extend_at, pointFrom_X]
  decide

example : readExtended (extendPoint sourcePoint) = (3, 5, 4, 2) := by
  simp only [readExtended, extend_at, pointFrom_X]
  decide

example : readOriginal (restrictPoint (moveExtended targetPoint)) = (6, 3, 2, 5) := by
  simp only [readOriginal, restrict_at, moveExtended_at, target_at]
  decide

example : readOriginal (moveOriginal (restrictPoint targetPoint)) = (6, 3, 2, 5) := by
  simp only [readOriginal, moveOriginal_at, restrict_at, target_at]
  decide

example : readOriginal (restrictPoint targetPoint) = (3, 6, 5, 2) := by
  simp only [readOriginal, restrict_at, target_at]
  decide

end WeilSpectrumExternalScalarExtensionTest
