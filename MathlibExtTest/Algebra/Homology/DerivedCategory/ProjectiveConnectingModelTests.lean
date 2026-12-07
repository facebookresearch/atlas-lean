/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveYonedaNaturality
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtFunctor
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.ZMod.Basic

meta import Mathlib.Tactic.NormNum

/-!
# Projective models of the integral source connecting map

The principal integral quotient by six has a source connecting class read
as minus one modulo six. Computing the class in two projective resolutions
and changing to two injective resolutions both give five. Coefficient
multiplication by two gives four. The next projective model vanishes by
the inverse of the dimension shift through the free middle object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ProjectiveConnectingModels

private abbrev C := ModuleCat.{0} ℤᵐᵒᵖ
private abbrev F : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev X : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 6
private abbrev d6 : F ⟶ F := ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 6
private abbrev q : F ⟶ X := cokernel.π d6
private def one : F := ULift.up (MulOpposite.op (1 : ℤ))
private def xone : X := q.hom one

private theorem regularSix : IsLeftRegular (6 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h

private def modSix : F →+ ZMod 6 where
  toFun x := (x.down.unop : ZMod 6)
  map_zero' := rfl
  map_add' x y := Int.cast_add _ _

private theorem relation_in_kernel : d6.hom.range.toAddSubgroup ≤ modSix.ker := by
  rintro y ⟨x, rfl⟩
  change ((6 * x.down.unop : ℤ) : ZMod 6) = 0
  rw [Int.cast_mul]
  norm_num

private def quotientReader : F ⧸ d6.hom.range →+ ZMod 6 :=
  QuotientAddGroup.lift d6.hom.range.toAddSubgroup modSix relation_in_kernel

private def readerX : X →+ ZMod 6 :=
  quotientReader.comp (ModuleCat.cokernelIsoRangeQuotient d6).hom.hom.toAddMonoidHom

private theorem readerX_one : readerX xone = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f := d6)) one
  change (ModuleCat.cokernelIsoRangeQuotient d6).hom.hom xone = d6.hom.range.mkQ one at h
  change quotientReader ((ModuleCat.cokernelIsoRangeQuotient d6).hom.hom xone) = 1
  rw [h]
  simp [modSix, one]

private theorem six_smul_X (x : X) : MulOpposite.op (6 : ℤ) • x = 0 := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective q).1 inferInstance x
  have h := ConcreteCategory.congr_hom (cokernel.condition d6) a
  change q.hom (d6.hom a) = 0 at h
  have hd : d6.hom a = MulOpposite.op (6 : ℤ) • a := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    change 6 * a.down.unop = a.down.unop * 6
    exact mul_comm _ _
  rw [hd, q.hom.map_smul] at h
  exact h

private abbrev actionX := AddCommGrpCat.ofHom
  (ModuleCat.RegularElement.coefficientRightAction ℤ 6 X)

private theorem readerX_action : actionX ≫ AddCommGrpCat.ofHom readerX = 0 := by
  apply AddCommGrpCat.ext
  intro x
  change readerX (MulOpposite.op (6 : ℤ) • x) = 0
  rw [six_smul_X, map_zero]

private def readerExt : AddCommGrpCat.of (Ext.{0} X X 1) ⟶ AddCommGrpCat.of (ZMod 6) :=
  (ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 regularSix).hom ≫
    cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_action

private abbrev S := ModuleCat.RegularElement.sequence.{0, 0} ℤ 6
private def hS : S.ShortExact := ModuleCat.RegularElement.sequence_shortExact.{0, 0} ℤ 6 regularSix
private def PF := ProjectiveResolution.self F
private def PX := ProjectiveResolution.of X
private def IX := InjectiveResolution.of X

private def baseClass : CohomologyClass PF.cochainComplex PX.cochainComplex 0 :=
  (Ext.projectiveYonedaEquiv PF PX 0).symm
    (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone))

private theorem baseClass_read : Ext.projectiveYonedaReader PF PX 0 baseClass =
    Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone) := by
  simp only [baseClass, ← Ext.projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]

private def boundaryModel : CohomologyClass PX.cochainComplex PX.cochainComplex 1 :=
  -((Ext.projectiveConnectingClass hS PX PF).comp baseClass (add_zero 1))

private theorem boundaryModel_read :
    Ext.projectiveYonedaReader PX PX 1 boundaryModel =
      Ext.δ hS 0 1 rfl (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone)) := by
  have h := Ext.δ_projective_product hS PX PF PX 0 baseClass
  rw [baseClass_read] at h
  have hsign : (1 : ℤ).negOnePow = (-1 : ℤˣ) := by norm_num
  rw [hsign] at h
  change Ext.δ hS 0 1 rfl (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone)) =
    (-1 : ℤ) • Ext.projectiveYonedaReader PX PX 1
      ((Ext.projectiveConnectingClass hS PX PF).comp baseClass (add_zero 1)) at h
  simpa only [boundaryModel, map_neg, neg_one_smul] using h.symm

private theorem boundary_value :
    readerExt.hom (Ext.projectiveYonedaReader PX PX 1 boundaryModel) = (5 : ZMod 6) := by
  rw [boundaryModel_read]
  change (cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_action).hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 regularSix).hom.hom
      (Ext.δ hS 0 1 rfl (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone)))) = 5
  rw [ModuleCat.RegularElement.connecting_coordinates, map_neg]
  have h := ConcreteCategory.congr_hom
    (cokernel.π_desc actionX (AddCommGrpCat.ofHom readerX) readerX_action) xone
  rw [h, readerX_one]
  norm_num

private def coefficientTwo : X ⟶ X := (2 : ℤ) • 𝟙 X

private theorem boundary_coefficient_value :
    readerExt.hom ((Ext.projectiveYonedaReader PX PX 1 boundaryModel).comp
      (Ext.mk₀ coefficientTwo) (add_zero _)) = (4 : ZMod 6) := by
  rw [coefficientTwo, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]
  change readerExt.hom ((1 + 1 : ℤ) • Ext.projectiveYonedaReader PX PX 1 boundaryModel) = 4
  rw [add_smul, one_smul, map_add, boundary_value]
  norm_num

private def sourceIdentity : ProjectiveResolution.Hom PX PX (𝟙 X) where
  hom := 𝟙 PX.complex
  hom_f_zero_comp_π_f_zero := by simp

private def coefficientLift : ProjectiveResolution.Hom PX PX coefficientTwo where
  hom := (2 : ℤ) • 𝟙 PX.complex
  hom_f_zero_comp_π_f_zero := by
    change ((2 : ℤ) • 𝟙 (PX.complex.X 0)) ≫ PX.π.f 0 = PX.π.f 0 ≫ (2 : ℤ) • 𝟙 X
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private def coefficientBoundaryModel : CohomologyClass PX.cochainComplex PX.cochainComplex 1 :=
  ((CohomologyClass.mk (Cocycle.ofHom sourceIdentity.hom')).comp boundaryModel (zero_add 1)).comp
    (CohomologyClass.mk (Cocycle.ofHom coefficientLift.hom')) (add_zero 1)

private theorem inverse_shift_zero
    (a : CohomologyClass PX.cochainComplex PX.cochainComplex 2) :
    (Ext.projectiveDimensionShift hS PX PF PX 1 (by decide)).symm a = 0 := by
  apply (Ext.projectiveYonedaEquiv PF PX 1).injective
  simp only [Ext.projectiveYonedaEquiv_apply, map_zero]
  exact Ext.eq_zero_of_projective _

example : readerExt.hom (Ext.projectiveYonedaReader PX PX 1 boundaryModel) =
    (5 : ZMod 6) := boundary_value

example : boundaryModel ≠ 0 := by
  intro h
  have hv := congrArg
    (fun a => readerExt.hom (Ext.projectiveYonedaReader PX PX 1 a)) h
  rw [boundary_value, map_zero, map_zero] at hv
  norm_num at hv

example : readerExt.hom (Ext.injectiveYonedaReader IX IX 1
    (Ext.projectiveInjectiveYonedaComparison PX PX IX IX 1 boundaryModel)) =
      (5 : ZMod 6) := by
  rw [Ext.projectiveInjectiveYonedaComparison_read]
  exact boundary_value

example : readerExt.hom ((Ext.projectiveYonedaReader PX PX 1 boundaryModel).comp
    (Ext.mk₀ coefficientTwo) (add_zero _)) = (4 : ZMod 6) := boundary_coefficient_value

example : readerExt.hom (Ext.projectiveYonedaReader PX PX 1 coefficientBoundaryModel) =
    (4 : ZMod 6) := by
  have h := Ext.projectiveYonedaReader_naturality PX PX PX PX sourceIdentity coefficientLift 1 boundaryModel
  rw [Ext.mk₀_id_comp] at h
  change Ext.projectiveYonedaReader PX PX 1 coefficientBoundaryModel = _ at h
  rw [h]
  exact boundary_coefficient_value

example (a : CohomologyClass PX.cochainComplex PX.cochainComplex 2) : a = 0 := by
  apply (Ext.projectiveDimensionShift hS PX PF PX 1 (by decide)).symm.injective
  simpa only [map_zero] using inverse_shift_zero a

end MathlibExtTest.ProjectiveConnectingModels
