/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
The chosen square-zero equalizer and the explicit subtype of square-zero elements both
represent the relative spectrum of the integer dual numbers. The map induced by
`ε ↦ -ε` reverses the signs of two distinct, nonzero Boolean-stage coordinates in
both representations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumRepresentationChangeTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W := DualNumber ℤ
private abbrev D := firstOrderInfinitesimals (C := Type) W
private abbrev coord := firstOrderInfinitesimals.ι (C := Type) W
private abbrev squareMap : W ⟶ W := (𝟙 W) * (𝟙 W)
private abbrev S := {z : W // squareMap z = (0 : W ⟶ W) z}
private abbrev subCoord : S ⟶ W := ↾Subtype.val
private abbrev explicitIso : D ≅ S := Types.equalizerIso squareMap (0 : W ⟶ W)

private def scalars : ℤ →+* (𝟙_ (Type 0) ⟶ W) where
  toFun n := ↾fun _ ↦ algebraMap ℤ W n
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (algebraMap ℤ W)
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (algebraMap ℤ W)
  map_add' m n := ConcreteCategory.hom_ext _ _ fun _ ↦ map_add (algebraMap ℤ W) m n
  map_mul' m n := ConcreteCategory.hom_ext _ _ fun _ ↦ map_mul (algebraMap ℤ W) m n

private abbrev diskRep := dualNumberRepresentableBy scalars
private abbrev subRep : (presheaf scalars W).RepresentableBy S :=
  diskRep.ofIsoObj explicitIso.symm
private abbrev comparison : D ≅ S := diskRep.uniqueUpToIso subRep

private def negateLinear : ℤ →ₗ[ℤ] ℤ := -LinearMap.id
private def negate : W →ₐ[ℤ] W := TrivSqZeroExt.map negateLinear
private abbrev diskNegate : D ⟶ D := WeilSpectrum.map diskRep diskRep negate
private abbrev subNegate : S ⟶ S := WeilSpectrum.map subRep subRep negate

private theorem negate_eps : negate DualNumber.eps = -(DualNumber.eps : W) := by
  change TrivSqZeroExt.map negateLinear (TrivSqZeroExt.inr 1) = _
  rw [TrivSqZeroExt.map_inr]
  rfl

private theorem subRep_eps {T : Type} (x : T ⟶ S) :
    (subRep.homEquiv x : PointHom scalars W T) DualNumber.eps = x ≫ subCoord := by
  change (diskRep.homEquiv (x ≫ explicitIso.inv) : PointHom scalars W T) DualNumber.eps = _
  rw [dualNumber_homEquiv_eps, Category.assoc]
  exact congrArg (x ≫ ·) (Types.equalizerIso_inv_comp_ι squareMap (0 : W ⟶ W))

private def coefficient (b : Bool) : ℤ := if b then 5 else -2
private def values : Bool ⟶ W := ↾fun b ↦ TrivSqZeroExt.inr (coefficient b)
private theorem values_sq : values * values = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change TrivSqZeroExt.inr (coefficient b) * TrivSqZeroExt.inr (coefficient b) = (0 : W)
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

private def input : Bool ⟶ D := firstOrderInfinitesimals.lift values values_sq
private theorem inputCoord : input ≫ coord = values := firstOrderInfinitesimals.lift_ι _ _

example : (TrivSqZeroExt.snd ((input ≫ coord) false),
    TrivSqZeroExt.snd ((input ≫ coord) true)) = (-2, 5) := by
  rw [inputCoord]
  rfl

private theorem negatedPoint (x : Bool ⟶ D) :
    (diskRep.homEquiv x : PointHom scalars W Bool) (negate DualNumber.eps) = -(x ≫ coord) := by
  let := PolynomialLocus.scalarAlgebra W scalars Bool
  rw [negate_eps, map_neg, dualNumber_homEquiv_eps]

private theorem negateThenCompareCoord :
    input ≫ diskNegate ≫ comparison.hom ≫ subCoord = -values := by
  let := PolynomialLocus.scalarAlgebra W scalars Bool
  have read := subRep_eps ((input ≫ diskNegate) ≫ comparison.hom)
  rw [homEquiv_comp_uniqueUpToIso, homEquiv_comp_map] at read
  change (diskRep.homEquiv input : PointHom scalars W Bool) (negate DualNumber.eps) = _ at read
  rw [negatedPoint, inputCoord] at read
  simpa only [Category.assoc] using read.symm

private theorem compareThenNegateCoord :
    input ≫ comparison.hom ≫ subNegate ≫ subCoord = -values := by
  let := PolynomialLocus.scalarAlgebra W scalars Bool
  have read := subRep_eps ((input ≫ comparison.hom) ≫ subNegate)
  rw [homEquiv_comp_map] at read
  change (subRep.homEquiv (input ≫ comparison.hom) : PointHom scalars W Bool)
    (negate DualNumber.eps) = _ at read
  rw [homEquiv_comp_uniqueUpToIso, negatedPoint, inputCoord] at read
  simpa only [Category.assoc] using read.symm

example : (TrivSqZeroExt.snd ((input ≫ diskNegate ≫ comparison.hom ≫ subCoord) false),
    TrivSqZeroExt.snd ((input ≫ diskNegate ≫ comparison.hom ≫ subCoord) true)) = (2, -5) := by
  rw [negateThenCompareCoord]
  change ((-(-2 : ℤ)), -(5 : ℤ)) = _
  decide

example : (TrivSqZeroExt.snd ((input ≫ comparison.hom ≫ subNegate ≫ subCoord) false),
    TrivSqZeroExt.snd ((input ≫ comparison.hom ≫ subNegate ≫ subCoord) true)) = (2, -5) := by
  rw [compareThenNegateCoord]
  change ((-(-2 : ℤ)), -(5 : ℤ)) = _
  decide

/-- The two comparisons with the same algebra identify the two induced spectrum maps. -/
example : diskNegate ≫ comparison.hom = comparison.hom ≫ subNegate := by
  change WeilSpectrum.map diskRep diskRep negate ≫ (diskRep.uniqueUpToIso subRep).hom =
    (diskRep.uniqueUpToIso subRep).hom ≫ WeilSpectrum.map subRep subRep negate
  rw [uniqueUpToIso_hom_eq_map, WeilSpectrum.map_comp, WeilSpectrum.map_comp,
    AlgHom.comp_id, AlgHom.id_comp]

end WeilSpectrumRepresentationChangeTest
