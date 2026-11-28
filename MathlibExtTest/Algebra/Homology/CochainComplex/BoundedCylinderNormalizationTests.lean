/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.CochainComplex.BoundedMappingCylinderNormalization
import MathlibExt.Algebra.Homology.CochainComplex.BoundedIsoWaldhausen
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
meta import Mathlib.Tactic.NormNum

/-!
# Bounded integer cylinders and their zero-source normalization

The integer complex concentrated in degree zero is bounded in the window `[0,0]`.
For its multiplication-by-two arrow, the two endpoint coefficients `(2,3)` give a cylinder
point projecting to seven. Both endpoints are degreewise split, and the cylinder vanishes
outside `[-1,0]`.

The canonical normalization of the zero-source cylinder sends the coefficient seven back
to seven. Its naturality transports multiplication by two to the cylinder and gives fourteen
on that nonzero point. The normalization projection is also a weak equivalence in the
ambient bounded Waldhausen structure. All comparisons use the actual cylinder maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.Bounded
open scoped ZeroObject

namespace MathlibExtTest.BoundedCylinderNormalization

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev shape := ComplexShape.up ℤ
private abbrev rawK := (HomologicalComplex.single C shape 0).obj Z

private lemma support (j : ℤ) (hj : j < 0 ∨ 0 < j) : IsZero (rawK.X j) := by
  apply HomologicalComplex.isZero_single_obj_X shape 0 Z j
  rcases hj with hj | hj
  · exact ne_of_lt hj
  · exact ne_of_gt hj

private abbrev K : CochainComplex.Bounded C := CochainComplex.Bounded.of C rawK 0 0 support
private abbrev rawTwice : rawK ⟶ rawK := (2 : ℕ) • 𝟙 rawK
private abbrev twice : K ⟶ K := ObjectProperty.homMk rawTwice
private abbrev arrow2 : Arrow (CochainComplex.Bounded C) := Arrow.mk twice
private abbrev cylinder := (mappingCylinderFunctor C).obj arrow2

private def degreeZeroIso : rawK.X 0 ≅ Z :=
  HomologicalComplex.singleObjXSelf shape 0 Z

private lemma coordinate_inverse (x : ℤ) :
    degreeZeroIso.hom.hom (degreeZeroIso.inv.hom x) = x :=
  ConcreteCategory.congr_hom degreeZeroIso.inv_hom_id x

private lemma twice_coordinate (z : rawK.X 0) :
    degreeZeroIso.hom.hom ((twice.hom.f 0).hom z) =
      2 * degreeZeroIso.hom.hom z := by
  change degreeZeroIso.hom.hom ((rawTwice.f 0).hom z) = _
  rw [rawTwice, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    ModuleCat.hom_nsmul, ModuleCat.hom_id]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]
  rw [nsmul_eq_mul]
  norm_num

private def sourcePoint (x : ℤ) : cylinder.obj.X 0 :=
  (((mappingCylinderFront C).app arrow2).hom.f 0).hom (degreeZeroIso.inv.hom x)

private def targetPoint (x : ℤ) : cylinder.obj.X 0 :=
  (((mappingCylinderBack C).app arrow2).hom.f 0).hom (degreeZeroIso.inv.hom x)

private def value : cylinder.obj.X 0 →ₗ[ℤ] ℤ :=
  degreeZeroIso.hom.hom.comp (((mappingCylinderProjection C).app arrow2).hom.f 0).hom

private lemma source_value (x : ℤ) : value (sourcePoint x) = 2 * x := by
  have h₀ : (mappingCylinderFront C).app arrow2 ≫
      (mappingCylinderProjection C).app arrow2 = twice :=
    congr_app (mappingCylinderFront_projection C) arrow2
  have h := congrArg (fun f : K ⟶ K => f.hom.f 0) h₀
  change ((mappingCylinderFront C).app arrow2).hom.f 0 ≫
    ((mappingCylinderProjection C).app arrow2).hom.f 0 = twice.hom.f 0 at h
  have hx := congrArg
    (fun f : rawK.X 0 ⟶ rawK.X 0 =>
      degreeZeroIso.hom.hom (f.hom (degreeZeroIso.inv.hom x))) h
  change value (sourcePoint x) =
    degreeZeroIso.hom.hom ((twice.hom.f 0).hom (degreeZeroIso.inv.hom x)) at hx
  exact hx.trans ((twice_coordinate _).trans
    (congrArg (fun z : ℤ => 2 * z) (coordinate_inverse x)))

private lemma target_value (x : ℤ) : value (targetPoint x) = x := by
  have h₀ : (mappingCylinderBack C).app arrow2 ≫
      (mappingCylinderProjection C).app arrow2 = 𝟙 K :=
    congr_app (mappingCylinderBack_projection C) arrow2
  have h := congrArg (fun f : K ⟶ K => f.hom.f 0) h₀
  change ((mappingCylinderBack C).app arrow2).hom.f 0 ≫
    ((mappingCylinderProjection C).app arrow2).hom.f 0 = 𝟙 (rawK.X 0) at h
  have hx := congrArg
    (fun f : rawK.X 0 ⟶ rawK.X 0 =>
      degreeZeroIso.hom.hom (f.hom (degreeZeroIso.inv.hom x))) h
  change value (targetPoint x) = degreeZeroIso.hom.hom (degreeZeroIso.inv.hom x) at hx
  exact hx.trans (coordinate_inverse x)

private def combinedPoint : cylinder.obj.X 0 := sourcePoint 2 + targetPoint 3

example : value combinedPoint = (7 : ℤ) := by
  rw [combinedPoint, map_add, source_value, target_value]
  norm_num

example : combinedPoint ≠ 0 := by
  intro hzero
  have h : value combinedPoint = (7 : ℤ) := by
    rw [combinedPoint, map_add, source_value, target_value]
    norm_num
  rw [hzero, map_zero] at h
  norm_num at h

example : degreewiseSplitMonomorphisms C ((mappingCylinderFront C).app arrow2) ∧
    degreewiseSplitMonomorphisms C ((mappingCylinderBack C).app arrow2) :=
  mappingCylinder_endpoints_split C arrow2

example : IsZero (cylinder.obj.X (-2)) :=
  mappingCylinder_isZero_outside C rawTwice 0 0 0 0 support support (-2) (by norm_num)

example : IsZero (cylinder.obj.X 1) :=
  mappingCylinder_isZero_outside C rawTwice 0 0 0 0 support support 1 (by norm_num)

private abbrev normalization := mappingCylinderZeroNatIso C
private abbrev zeroCylinderFunctor := Waldhausen.zeroArrowFunctor ⋙ mappingCylinderFunctor C
private abbrev zeroCylinder := zeroCylinderFunctor.obj K

private def normalizedPoint (x : ℤ) : zeroCylinder.obj.X 0 :=
  ((normalization.inv.app K).hom.f 0).hom (degreeZeroIso.inv.hom x)

private def normalizedValue : zeroCylinder.obj.X 0 →ₗ[ℤ] ℤ :=
  degreeZeroIso.hom.hom.comp ((normalization.hom.app K).hom.f 0).hom

private lemma normalized_value (x : ℤ) : normalizedValue (normalizedPoint x) = x := by
  have h := congrArg (fun f : K ⟶ K => f.hom.f 0) ((normalization.app K).inv_hom_id)
  change (normalization.inv.app K).hom.f 0 ≫ (normalization.hom.app K).hom.f 0 =
    𝟙 (rawK.X 0) at h
  have hx := congrArg
    (fun f : rawK.X 0 ⟶ rawK.X 0 =>
      degreeZeroIso.hom.hom (f.hom (degreeZeroIso.inv.hom x))) h
  change normalizedValue (normalizedPoint x) =
    degreeZeroIso.hom.hom (degreeZeroIso.inv.hom x) at hx
  exact hx.trans (coordinate_inverse x)

example : normalizedValue (normalizedPoint 7) = (7 : ℤ) := normalized_value 7

example : normalizedPoint 7 ≠ 0 := by
  intro hzero
  have h := normalized_value 7
  rw [hzero, map_zero] at h
  norm_num at h

example : normalizedValue (((zeroCylinderFunctor.map twice).hom.f 0).hom
    (normalizedPoint 7)) = (14 : ℤ) := by
  have h := congrArg (fun f : zeroCylinder ⟶ K => f.hom.f 0)
    (normalization.hom.naturality twice)
  change (zeroCylinderFunctor.map twice).hom.f 0 ≫ (normalization.hom.app K).hom.f 0 =
    (normalization.hom.app K).hom.f 0 ≫ twice.hom.f 0 at h
  have hx := congrArg
    (fun f : zeroCylinder.obj.X 0 ⟶ rawK.X 0 =>
      degreeZeroIso.hom.hom (f.hom (normalizedPoint 7))) h
  change normalizedValue (((zeroCylinderFunctor.map twice).hom.f 0).hom
    (normalizedPoint 7)) = degreeZeroIso.hom.hom ((twice.hom.f 0).hom
      (((normalization.hom.app K).hom.f 0).hom (normalizedPoint 7))) at hx
  have hv := hx.trans (twice_coordinate _)
  change normalizedValue (((zeroCylinderFunctor.map twice).hom.f 0).hom
    (normalizedPoint 7)) = 2 * normalizedValue (normalizedPoint 7) at hv
  rw [normalized_value] at hv
  norm_num at hv
  exact hv

example :
    letI := ambientWaldhausenCategory (𝟭 C)
    IsWeakEquivalence (normalization.hom.app K) := by
  letI := ambientWaldhausenCategory (𝟭 C)
  exact (WaldhausenCategoryWithoutGluing.weakEquivalences
    (C := CochainComplex.Bounded C)).of_isIso _

end MathlibExtTest.BoundedCylinderNormalization
