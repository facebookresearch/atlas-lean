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
Points of the direct and iterated tensor algebras over `ZMod 7` are supplied by
the tensor-product universal property. The inverse comparisons restrict these
points by inserting the units of `ZMod 7` and, in the iterated case, `ZMod 21`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumExternalScalarExtensionTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj Algebra.TensorProduct.rightAlgebra

private abbrev S := ZMod 21
private def reduction : S →+* L := ZMod.castHom (by decide : 7 ∣ 21) L

local instance : Algebra S L := reduction.toAlgebra

local instance : IsScalarTower ℤ S L :=
  IsScalarTower.of_algebraMap_eq fun z ↦ (map_intCast reduction z).symm

private abbrev middleScalars := scalars.comp (algebraMap S L)
private abbrev twiceRestricted := middleScalars.comp (algebraMap ℤ S)
private abbrev Middle := W ⊗[ℤ] S
private abbrev Nested := Middle ⊗[S] L
private abbrev Direct := W ⊗[ℤ] L

private def nestedValues (i : Bool) : Bool ⟶ L :=
  ↾fun b ↦ if i then (if b then 3 else 1) else (if b then 6 else 4)

private def directValues (i : Bool) : Bool ⟶ L :=
  ↾fun b ↦ if i then (if b then 4 else 6) else (if b then 5 else 2)

private def nestedPolynomial : PointHom twiceRestricted W Bool :=
  letI := PolynomialLocus.scalarAlgebra L twiceRestricted Bool
  MvPolynomial.aeval nestedValues

private def directPolynomial : PointHom restrictedScalars W Bool :=
  letI := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  MvPolynomial.aeval directValues

private theorem nestedPolynomial_X (i : Bool) :
    nestedPolynomial (MvPolynomial.X i) = nestedValues i := by
  let := PolynomialLocus.scalarAlgebra L twiceRestricted Bool
  exact MvPolynomial.aeval_X nestedValues i

private theorem directPolynomial_X (i : Bool) :
    directPolynomial (MvPolynomial.X i) = directValues i := by
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  exact MvPolynomial.aeval_X directValues i

private theorem middleStageTower {k : Type} [CommRing k] [Algebra k S] :
    letI := PolynomialLocus.scalarAlgebra L middleScalars Bool
    letI := PolynomialLocus.scalarAlgebra L (middleScalars.comp (algebraMap k S)) Bool
    IsScalarTower k S (Bool ⟶ L) := by
  let := PolynomialLocus.scalarAlgebra L middleScalars Bool
  let := PolynomialLocus.scalarAlgebra L (middleScalars.comp (algebraMap k S)) Bool
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private def middleSeed : PointHom middleScalars Middle Bool := by
  let := PolynomialLocus.scalarAlgebra L middleScalars Bool
  let := PolynomialLocus.scalarAlgebra L twiceRestricted Bool
  let := middleStageTower (k := ℤ)
  exact (Algebra.TensorProduct.lift (Algebra.ofId S (Bool ⟶ L)) nestedPolynomial
    (fun _ _ ↦ Commute.all _ _)).comp (Algebra.TensorProduct.commRight ℤ S W).symm.toAlgHom

private def terminalNested : PointHom scalars Nested Bool := by
  let := PolynomialLocus.scalarAlgebra L scalars Bool
  let := PolynomialLocus.scalarAlgebra L middleScalars Bool
  let := stageTower (k := S)
  exact (Algebra.TensorProduct.lift (Algebra.ofId L (Bool ⟶ L)) middleSeed
    (fun _ _ ↦ Commute.all _ _)).comp (Algebra.TensorProduct.commRight S L Middle).symm.toAlgHom

private def terminalDirect : PointHom scalars Direct Bool := by
  let := PolynomialLocus.scalarAlgebra L scalars Bool
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let := stageTower (k := ℤ)
  exact (Algebra.TensorProduct.lift (Algebra.ofId L (Bool ⟶ L)) directPolynomial
    (fun _ _ ↦ Commute.all _ _)).comp (Algebra.TensorProduct.commRight ℤ L W).symm.toAlgHom

private theorem middle_tmul (a : W) (b : S) : middleSeed (a ⊗ₜ[ℤ] b) =
    ((CartesianMonoidalCategory.toUnit Bool) ≫ middleScalars b) * nestedPolynomial a := by
  let := PolynomialLocus.scalarAlgebra L middleScalars Bool
  let := PolynomialLocus.scalarAlgebra L twiceRestricted Bool
  let := middleStageTower (k := ℤ)
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S (Bool ⟶ L)) nestedPolynomial
    (fun _ _ ↦ Commute.all _ _) b a

private theorem nested_terminal_one (a : Middle) :
    terminalNested (a ⊗ₜ[S] (1 : L)) = middleSeed a := by
  let := PolynomialLocus.scalarAlgebra L scalars Bool
  let := PolynomialLocus.scalarAlgebra L middleScalars Bool
  let := stageTower (k := S)
  unfold terminalNested
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.commRight_symm_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem direct_terminal_one (a : W) :
    terminalDirect (a ⊗ₜ[ℤ] (1 : L)) = directPolynomial a := by
  let := PolynomialLocus.scalarAlgebra L scalars Bool
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  let := stageTower (k := ℤ)
  unfold terminalDirect
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.commRight_symm_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private abbrev backMiddle :=
  (externalScalarPointEquiv (K := S) scalars Middle Bool).symm terminalNested
private abbrev backNested :=
  (externalScalarPointEquiv (K := ℤ) middleScalars W Bool).symm backMiddle
private abbrev backDirect :=
  (externalScalarPointEquiv (K := ℤ) scalars W Bool).symm terminalDirect

private theorem backMiddle_at (a : Middle) : backMiddle a = middleSeed a :=
  (externalScalarPointEquiv_symm_apply (K := S) scalars Middle Bool terminalNested a).trans
    (nested_terminal_one a)

private theorem backNested_X (i : Bool) : backNested (MvPolynomial.X i) = nestedValues i := by
  have h : backNested (MvPolynomial.X i) = backMiddle (MvPolynomial.X i ⊗ₜ[ℤ] (1 : S)) := rfl
  rw [h, backMiddle_at, middle_tmul, map_one, MonObj.comp_one, one_mul, nestedPolynomial_X]

private theorem backDirect_X (i : Bool) : backDirect (MvPolynomial.X i) = directValues i := by
  have h : backDirect (MvPolynomial.X i) = terminalDirect (MvPolynomial.X i ⊗ₜ[ℤ] (1 : L)) := rfl
  rw [h, direct_terminal_one, directPolynomial_X]

example : ((backNested (MvPolynomial.X false)) false, (backNested (MvPolynomial.X false)) true,
    (backNested (MvPolynomial.X true)) false, (backNested (MvPolynomial.X true)) true) =
      (4, 6, 1, 3) := by
  simp only [backNested_X]
  decide

example : ((backDirect (MvPolynomial.X false)) false, (backDirect (MvPolynomial.X false)) true,
    (backDirect (MvPolynomial.X true)) false, (backDirect (MvPolynomial.X true)) true) =
      (2, 5, 6, 4) := by
  simp only [backDirect_X]
  decide

/-- The first inverse inserts the terminal unit but still reads the supplied middle coefficient. -/
example : ((backMiddle (MvPolynomial.X false ⊗ₜ[ℤ] (9 : S))) false,
    (backMiddle (MvPolynomial.X false ⊗ₜ[ℤ] (9 : S))) true) = (1, 5) := by
  rw [backMiddle_at, middle_tmul, nestedPolynomial_X]
  have h : algebraMap S L (9 : S) = (2 : L) := by
    change reduction (9 : S) = (2 : L)
    exact (show reduction (9 : S) = (9 : L) from map_ofNat reduction 9).trans (by decide)
  change (algebraMap S L (9 : S) * nestedValues false false,
    algebraMap S L (9 : S) * nestedValues false true) = (1, 5)
  rw [h]
  decide

end WeilSpectrumExternalScalarExtensionTest
