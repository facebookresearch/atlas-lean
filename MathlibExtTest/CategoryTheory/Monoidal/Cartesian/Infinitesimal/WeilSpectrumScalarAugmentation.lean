/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
The scalar inclusion and augmentation of the integer dual numbers induce a split
pair on their native relative spectra. The composite on the disk fixes the
augmentation point but sends a nonzero infinitesimal to zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumScalarAugmentationTests

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W := DualNumber ℤ
private abbrev U := 𝟙_ (Type 0)
private abbrev D := firstOrderInfinitesimals (C := Type) W
private abbrev diskCoord := firstOrderInfinitesimals.ι (C := Type) W

private def scalars : ℤ →+* (U ⟶ W) where
  toFun n := ↾fun _ ↦ algebraMap ℤ W n
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap ℤ W)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap ℤ W)
  map_add' m n := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap ℤ W) m n
  map_mul' m n := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap ℤ W) m n

private abbrev baseRep := unitRepresentableBy scalars
private abbrev dualRep := dualNumberRepresentableBy scalars
private abbrev scalarInclusion : ℤ →ₐ[ℤ] W := Algebra.ofId ℤ W
private abbrev augmentation : W →ₐ[ℤ] ℤ := TrivSqZeroExt.fstHom ℤ ℤ ℤ

private abbrev project : D ⟶ U := WeilSpectrum.map dualRep baseRep scalarInclusion
private abbrev insert : U ⟶ D := WeilSpectrum.map baseRep dualRep augmentation

private theorem insert_eval (w : W) :
    (dualRep.homEquiv insert : PointHom scalars W U) w = toUnit U ≫ scalars (augmentation w) := by
  let := PolynomialLocus.scalarAlgebra W scalars U
  have h : dualRep.homEquiv insert = (baseRep.homEquiv (𝟙 U)).comp augmentation :=
    dualRep.homEquiv.apply_symm_apply _
  exact (congrArg (fun f : PointHom scalars W U ↦ f w) h).trans
    (PolynomialLocus.scalarAlgebra_algebraMap W scalars U (augmentation w))

private theorem project_eval (n : ℤ) :
    (baseRep.homEquiv project : PointHom scalars ℤ D) n = toUnit D ≫ scalars n := by
  let := PolynomialLocus.scalarAlgebra W scalars D
  have h : baseRep.homEquiv project = (dualRep.homEquiv (𝟙 D)).comp scalarInclusion :=
    baseRep.homEquiv.apply_symm_apply _
  let f : PointHom scalars W D := dualRep.homEquiv (𝟙 D)
  have hs : f (scalarInclusion n) = algebraMap ℤ (D ⟶ W) n :=
    @AlgHom.commutes ℤ W (D ⟶ W) _ _ _ _ (PolynomialLocus.scalarAlgebra W scalars D) f n
  exact (congrArg (fun f : PointHom scalars ℤ D ↦ f n) h).trans
    (hs.trans (PolynomialLocus.scalarAlgebra_algebraMap W scalars D n))

private theorem insert_coord : insert ≫ diskCoord = 0 := by
  rw [← dualNumber_homEquiv_eps scalars]
  exact (insert_eval DualNumber.eps).trans (by rw [show augmentation DualNumber.eps = 0 from rfl,
    map_zero, AddMonObj.comp_zero])

private theorem split : insert ≫ project = 𝟙 U := toUnit_unique _ _

example : SplitMono insert := ⟨project, split⟩
example : SplitEpi project := ⟨insert, split⟩

/-- The spectrum map of augmentation is the actual zero point, and the composite fixes it. -/
example : basepoint dualRep augmentation = firstOrderInfinitesimals.zero W ∧
    basepoint dualRep augmentation ≫ project ≫ insert = basepoint dualRep augmentation := by
  constructor
  · apply firstOrderInfinitesimals.hom_ext
    exact insert_coord.trans (firstOrderInfinitesimals.zero_ι W).symm
  · change insert ≫ project ≫ insert = insert
    rw [← Category.assoc, split, Category.id_comp]

private def value : Bool ⟶ W := ↾fun b ↦ TrivSqZeroExt.inr (if b then 3 else -1 : ℤ)
private theorem value_sq : value * value = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change TrivSqZeroExt.inr (if b then 3 else -1 : ℤ) * TrivSqZeroExt.inr _ = (0 : W)
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

private def point : Bool ⟶ D := firstOrderInfinitesimals.lift value value_sq
private theorem point_coord : point ≫ diskCoord = value := firstOrderInfinitesimals.lift_ι _ _

/-- The intermediate scalar point and the reinserted point both read the original scalar. -/
example : ((baseRep.homEquiv (point ≫ project) : PointHom scalars ℤ Bool) (-7)) true = -7 ∧
    ((dualRep.homEquiv (point ≫ project ≫ insert) : PointHom scalars W Bool)
      (scalarInclusion (-7))) true = -7 := by
  constructor
  · rw [baseRep.homEquiv_comp, presheaf_map_apply]
    exact (congrArg (fun f : D ⟶ W ↦ (point ≫ f) true) (project_eval (-7))).trans rfl
  · rw [← Category.assoc point project insert, dualRep.homEquiv_comp, presheaf_map_apply,
      insert_eval]
    rfl

private theorem original_eps :
    TrivSqZeroExt.snd (((dualRep.homEquiv point : PointHom scalars W Bool)
      DualNumber.eps) true) = 3 := by
  rw [dualNumber_homEquiv_eps, point_coord]
  rfl

private theorem projected_eps :
    ((dualRep.homEquiv (point ≫ project ≫ insert) : PointHom scalars W Bool)
      DualNumber.eps) true = 0 := by
  rw [dualNumber_homEquiv_eps, Category.assoc, Category.assoc, insert_coord, AddMonObj.comp_zero,
    AddMonObj.comp_zero]
  rfl

example : TrivSqZeroExt.snd (((dualRep.homEquiv point : PointHom scalars W Bool)
      DualNumber.eps) true) = 3 ∧
    ((dualRep.homEquiv (point ≫ project ≫ insert) : PointHom scalars W Bool)
      DualNumber.eps) true = 0 := ⟨original_eps, projected_eps⟩

/-- The opposite composite is not the identity of the disk. -/
example : project ≫ insert ≠ 𝟙 D := by
  intro h
  have hn := congrArg (fun p : D ⟶ D ↦ TrivSqZeroExt.snd
    (((dualRep.homEquiv (point ≫ p) : PointHom scalars W Bool) DualNumber.eps) true)) h
  change TrivSqZeroExt.snd (((dualRep.homEquiv (point ≫ project ≫ insert) :
      PointHom scalars W Bool) DualNumber.eps) true) =
    TrivSqZeroExt.snd (((dualRep.homEquiv (point ≫ 𝟙 D) :
      PointHom scalars W Bool) DualNumber.eps) true) at hn
  rw [projected_eps, Category.comp_id, original_eps] at hn
  exact (by decide : (0 : ℤ) ≠ 3) hn

end WeilSpectrumScalarAugmentationTests
