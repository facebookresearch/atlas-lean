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
Over the Boolean stage, compare extending directly from `ℤ` to `ZMod 7` with
extending through `ZMod 21`. Pure tensors detect both scalar factors separately.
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
private abbrev Partial := W ⊗[ℤ] S
private abbrev Iterated := Partial ⊗[S] L
private abbrev Direct := W ⊗[ℤ] L

example : twiceRestricted = restrictedScalars := by
  change (scalars.comp (algebraMap S L)).comp (algebraMap ℤ S) = scalars.comp (algebraMap ℤ L)
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq ℤ S L]

private def seed (i : Bool) : Bool ⟶ L :=
  ↾fun t ↦ if i then (if t then 4 else 1) else (if t then 5 else 2)

private def sourceThroughMiddle : PointHom twiceRestricted W Bool :=
  letI := PolynomialLocus.scalarAlgebra L twiceRestricted Bool
  MvPolynomial.aeval seed

private def sourceDirect : PointHom restrictedScalars W Bool :=
  letI := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  MvPolynomial.aeval seed

private theorem sourceThroughMiddle_X (i : Bool) :
    sourceThroughMiddle (MvPolynomial.X i) = seed i := by
  let := PolynomialLocus.scalarAlgebra L twiceRestricted Bool
  exact MvPolynomial.aeval_X seed i

private theorem sourceDirect_X (i : Bool) : sourceDirect (MvPolynomial.X i) = seed i := by
  let := PolynomialLocus.scalarAlgebra L restrictedScalars Bool
  exact MvPolynomial.aeval_X seed i

private abbrev partialPoint : PointHom middleScalars Partial Bool :=
  externalScalarPointEquiv (K := ℤ) middleScalars W Bool sourceThroughMiddle

private abbrev iteratedPoint : PointHom scalars Iterated Bool :=
  externalScalarPointEquiv (K := S) scalars Partial Bool partialPoint

private abbrev directPoint : PointHom scalars Direct Bool :=
  externalScalarPointEquiv (K := ℤ) scalars W Bool sourceDirect

private theorem partial_at (a : W) (b : S) (t : Bool) :
    (partialPoint (a ⊗ₜ[ℤ] b)) t = algebraMap S L b * (sourceThroughMiddle a) t :=
  ConcreteCategory.congr_hom
    (externalScalarPointEquiv_tmul middleScalars W Bool sourceThroughMiddle a b) t

private theorem iterated_at (a : W) (b : S) (c : L) (t : Bool) :
    (iteratedPoint ((a ⊗ₜ[ℤ] b) ⊗ₜ[S] c)) t =
      c * (algebraMap S L b * (sourceThroughMiddle a) t) := by
  have h : iteratedPoint ((a ⊗ₜ[ℤ] b) ⊗ₜ[S] c) =
      (CartesianMonoidalCategory.toUnit Bool ≫ scalars c) * partialPoint (a ⊗ₜ[ℤ] b) :=
    externalScalarPointEquiv_tmul (K := S) scalars Partial Bool partialPoint (a ⊗ₜ[ℤ] b) c
  have ht := ConcreteCategory.congr_hom h t
  change (iteratedPoint ((a ⊗ₜ[ℤ] b) ⊗ₜ[S] c)) t = c * (partialPoint (a ⊗ₜ[ℤ] b)) t at ht
  exact ht.trans (congrArg (c * ·) (partial_at a b t))

private theorem direct_at (a : W) (c : L) (t : Bool) :
    (directPoint (a ⊗ₜ[ℤ] c)) t = c * (sourceDirect a) t :=
  ConcreteCategory.congr_hom (externalScalarPointEquiv_tmul scalars W Bool sourceDirect a c) t

private abbrev x : W := MvPolynomial.X false

private theorem middleCoefficient : algebraMap S L (9 : S) = (2 : L) := by
  change reduction (9 : S) = (2 : L)
  have h : reduction (9 : S) = (9 : L) := map_ofNat reduction 9
  exact h.trans (by decide)

example : ((partialPoint (x ⊗ₜ[ℤ] (9 : S))) false,
    (partialPoint (x ⊗ₜ[ℤ] (9 : S))) true) = (4, 3) := by
  simp only [partial_at, middleCoefficient, x, sourceThroughMiddle_X]
  decide

example : ((iteratedPoint ((x ⊗ₜ[ℤ] (9 : S)) ⊗ₜ[S] (3 : L))) false,
    (iteratedPoint ((x ⊗ₜ[ℤ] (9 : S)) ⊗ₜ[S] (3 : L))) true) = (5, 2) := by
  simp only [iterated_at, middleCoefficient, x, sourceThroughMiddle_X]
  decide

example : ((directPoint (x ⊗ₜ[ℤ] (6 : L))) false,
    (directPoint (x ⊗ₜ[ℤ] (6 : L))) true) = (5, 2) := by
  simp only [direct_at, x, sourceDirect_X]
  decide

/-- Omitting only the middle coefficient changes both readings. -/
example : ((iteratedPoint ((x ⊗ₜ[ℤ] (1 : S)) ⊗ₜ[S] (3 : L))) false,
    (iteratedPoint ((x ⊗ₜ[ℤ] (1 : S)) ⊗ₜ[S] (3 : L))) true) = (6, 1) := by
  simp only [iterated_at, map_one, one_mul, x, sourceThroughMiddle_X]
  decide

/-- Omitting only the terminal coefficient leaves the partial readings. -/
example : ((iteratedPoint ((x ⊗ₜ[ℤ] (9 : S)) ⊗ₜ[S] (1 : L))) false,
    (iteratedPoint ((x ⊗ₜ[ℤ] (9 : S)) ⊗ₜ[S] (1 : L))) true) = (4, 3) := by
  simp only [iterated_at, one_mul, middleCoefficient, x, sourceThroughMiddle_X]
  decide

private def collapse : Iterated ≃ₐ[L] Direct :=
  (Algebra.TensorProduct.commRight S L Partial).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
      (Algebra.TensorProduct.commRight ℤ S W).symm).trans <|
    (Algebra.TensorProduct.cancelBaseChange ℤ S L L W).trans
      (Algebra.TensorProduct.commRight ℤ L W)

/-- Check that the two independently read tensors correspond under native base change. -/
example : collapse ((x ⊗ₜ[ℤ] (9 : S)) ⊗ₜ[S] (3 : L)) = x ⊗ₜ[ℤ] (6 : L) := by
  simp only [collapse, AlgEquiv.trans_apply, Algebra.TensorProduct.commRight_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.commRight_tmul,
    Algebra.smul_def, middleCoefficient]
  rfl

end WeilSpectrumExternalScalarExtensionTest
