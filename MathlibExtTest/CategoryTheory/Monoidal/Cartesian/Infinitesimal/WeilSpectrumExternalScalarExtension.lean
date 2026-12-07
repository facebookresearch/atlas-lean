/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumExternalScalarExtension
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
A point of a two-generator integer polynomial algebra takes distinct values at a Boolean
stage over `ZMod 7`. Extending the scalars multiplies by the specified residue in each pure
tensor; restricting to the point `true` retains the two generator values.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumExternalScalarExtensionTest

open WeilSpectrum

attribute [local instance] PointwiseRingTest.typeCommRingObj Algebra.TensorProduct.rightAlgebra

private abbrev L := ZMod 7
private abbrev W := MvPolynomial Bool ℤ

private def scalars : L →+* (𝟙_ (Type 0) ⟶ L) where
  toFun a := ↾fun _ ↦ a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev restrictedScalars : ℤ →+* (𝟙_ (Type 0) ⟶ L) :=
  scalars.comp (algebraMap ℤ L)

private def generator (i : Bool) : Bool ⟶ L :=
  ↾fun t ↦ if i then (if t then 5 else 3) else (if t then 4 else 2)

private def polynomialPoint : PointHom restrictedScalars W Bool :=
  letI := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  MvPolynomial.aeval generator

private theorem polynomialPoint_X (i : Bool) :
    polynomialPoint (MvPolynomial.X i) = generator i := by
  let _ := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  exact MvPolynomial.aeval_X generator i

private theorem stageTower {k : Type} [CommRing k] [Algebra k L] :
    letI := PolynomialLocus.scalarAlgebra L scalars Bool
    letI := PolynomialLocus.scalarAlgebra L (scalars.comp (algebraMap k L)) Bool
    IsScalarTower k L (Bool ⟶ L) := by
  let _ := PolynomialLocus.scalarAlgebra L scalars Bool
  let _ := PolynomialLocus.scalarAlgebra L (scalars.comp (algebraMap k L)) Bool
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private abbrev comparison := externalScalarExtensionIso (K := ℤ) scalars W

-- Read the actual forward component by the native scalar-extension formula.
example : ((comparison.hom.app (op Bool) polynomialPoint : PointHom scalars (W ⊗[ℤ] L) Bool)
      (MvPolynomial.X false ⊗ₜ[ℤ] (2 : L))) true = 1 ∧
    ((comparison.hom.app (op Bool) polynomialPoint : PointHom scalars (W ⊗[ℤ] L) Bool)
      (MvPolynomial.X true ⊗ₜ[ℤ] (2 : L))) false = 6 := by
  let _ := PolynomialLocus.scalarAlgebra L scalars Bool
  let _ := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let _ := stageTower (k := ℤ)
  have h (i x : Bool) :
      ((comparison.hom.app (op Bool) polynomialPoint : PointHom scalars (W ⊗[ℤ] L) Bool)
        (MvPolynomial.X i ⊗ₜ[ℤ] (2 : L))) x = (2 : L) * generator i x := by
    change (AlgHom.liftEquiv ℤ L W (Bool ⟶ L) polynomialPoint
      ((2 : L) ⊗ₜ[ℤ] MvPolynomial.X i)) x = _
    rw [AlgHom.liftEquiv_tmul, polynomialPoint_X]
    rfl
  exact ⟨(h false true).trans (by decide), (h true false).trans (by decide)⟩

-- Supply an extended point directly using the two commuting coefficient maps.
private def extendedPoint : PointHom scalars (W ⊗[ℤ] L) Bool := by
  let _ := PolynomialLocus.scalarAlgebra L scalars Bool
  let _ := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let _ := stageTower (k := ℤ)
  exact (Algebra.TensorProduct.lift (Algebra.ofId L (Bool ⟶ L)) polynomialPoint
    (fun _ _ ↦ Commute.all _ _)).comp (Algebra.TensorProduct.commRight ℤ L W).symm.toAlgHom

private theorem extendedPoint_generator (i : Bool) :
    extendedPoint (MvPolynomial.X i ⊗ₜ[ℤ] (1 : L)) = generator i := by
  let _ := PolynomialLocus.scalarAlgebra L scalars Bool
  let _ := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let _ := stageTower (k := ℤ)
  unfold extendedPoint
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.commRight_symm_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, polynomialPoint_X]

private def pickTrue : PUnit ⟶ Bool := ↾fun _ ↦ true

private abbrev restrictedPoint : PointHom scalars (W ⊗[ℤ] L) PUnit :=
  (presheaf scalars (W ⊗[ℤ] L)).map pickTrue.op extendedPoint

-- Read the inverse on the actual restriction of the independently supplied extended point.
example : ((comparison.inv.app (op PUnit) restrictedPoint : PointHom restrictedScalars W PUnit)
      (MvPolynomial.X false)) PUnit.unit = 4 ∧
    ((comparison.inv.app (op PUnit) restrictedPoint : PointHom restrictedScalars W PUnit)
      (MvPolynomial.X true)) PUnit.unit = 5 := by
  have h (i : Bool) :
      ((comparison.inv.app (op PUnit) restrictedPoint : PointHom restrictedScalars W PUnit)
        (MvPolynomial.X i)) PUnit.unit = generator i true := by
    change (restrictedPoint (MvPolynomial.X i ⊗ₜ[ℤ] (1 : L))) PUnit.unit = _
    rw [restrictedPoint, presheaf_map_apply, extendedPoint_generator]
    rfl
  exact ⟨(h false).trans (by decide), (h true).trans (by decide)⟩

end WeilSpectrumExternalScalarExtensionTest
