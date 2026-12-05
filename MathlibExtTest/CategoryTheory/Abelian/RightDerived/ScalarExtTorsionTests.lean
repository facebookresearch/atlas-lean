/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.RightDerived.NatTransLinear
import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic

/-!
# Scalar transformations on a nonzero first Ext class

The principal right quotient by two and the lifted coefficient `ZMod 6` give a first Ext
class represented by one. The canonical right-derived Coyoneda comparison transports it
to degree one of the right-derived Hom functor. A coefficient-cokernel detector reads it
as one in `ZMod 2`, so both the Ext class and the derived class are nonzero.

Multiplication by three preserves the actual derived class, while multiplication by two
annihilates it. The detector records the corresponding values one and zero. The same
computations hold for the derived coefficient maps. The
new target-only scalar/additivity API and its Hom linear map are used on these actual
classes, with the coefficient lifted from universe zero to universe one.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits ModuleCat.RegularElement

namespace MathlibExtTest.RightDerivedScalarExt

private instance : Module ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ :=
  Module.compHom _ (Int.castRingHom (ZMod 6)).op

private abbrev N : ModuleCat.{0} ℤᵐᵒᵖ := ModuleCat.of ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ
private abbrev M : ModuleCat.{1} ℤᵐᵒᵖ := (ModuleCat.uliftFunctor.{1, 0} ℤᵐᵒᵖ).obj N
private instance : Module ℤᵐᵒᵖ M := M.isModule
private abbrev Q := quotient.{0, 1} ℤ 2

private lemma regular_two : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def oneM : M := ULift.up (MulOpposite.op (1 : ZMod 6))
private def reduceRing : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) _

private def detectorAdd : M →+ ULift.{1} (ZMod 2) where
  toFun m := ULift.up (reduceRing m.down.unop)
  map_zero' := by apply ULift.ext; exact reduceRing.map_zero
  map_add' x y := by apply ULift.ext; exact reduceRing.map_add _ _

private lemma detector_action :
    AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M) ≫
      AddCommGrpCat.ofHom detectorAdd = 0 := by
  apply AddCommGrpCat.ext
  intro m
  apply ULift.ext
  change reduceRing (m.down.unop * (2 : ZMod 6)) = 0
  rw [map_mul]
  have htwo : reduceRing (2 : ZMod 6) = 0 :=
    (map_natCast reduceRing 2).trans (by decide)
  rw [htwo, mul_zero]

private def detector : coefficientRightCokernel ℤ 2 M ⟶
    AddCommGrpCat.of (ULift.{1} (ZMod 2)) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M))
    (AddCommGrpCat.ofHom detectorAdd) detector_action

private def ξ : Ext.{1} Q M 1 :=
  quotientExtOneClass.{0, 1} ℤ M 2 regular_two oneM

private abbrev F : ModuleCat.{1} ℤᵐᵒᵖ ⥤ AddCommGrpCat.{1} :=
  preadditiveCoyoneda.obj (Opposite.op Q)

private def E : (F.rightDerived 1).obj M ≅ AddCommGrpCat.of (Ext.{1} Q M 1) :=
  (rightDerivedCoyonedaIsoExtFunctorObj Q 1).app M

private def ζ : (F.rightDerived 1).obj M := E.inv.hom ξ

private def comparison : (F.rightDerived 1).obj M ≅ coefficientRightCokernel ℤ 2 M :=
  E ≪≫ quotientExtOneIso.{0, 1} ℤ M 2 regular_two

private def derivedDetector : (F.rightDerived 1).obj M ⟶
    AddCommGrpCat.of (ULift.{1} (ZMod 2)) :=
  comparison.hom ≫ detector

private def coordinateHom : (F.rightDerived 1).obj M →+ ZMod 2 :=
  (AddEquiv.ulift : ULift.{1} (ZMod 2) ≃+ ZMod 2).toAddMonoidHom.comp derivedDetector.hom

private lemma ext_coordinate :
    (detector.hom ((quotientExtOneIso.{0, 1} ℤ M 2 regular_two).hom.hom ξ)).down = 1 := by
  have hξ : (quotientExtOneIso.{0, 1} ℤ M 2 regular_two).hom.hom ξ =
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M))).hom oneM :=
    quotientExtOneIso_class ℤ M 2 regular_two oneM
  have hπ := cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M))
    (AddCommGrpCat.ofHom detectorAdd) detector_action
  have hd := congrArg
    (fun f : AddCommGrpCat.of M ⟶ AddCommGrpCat.of (ULift.{1} (ZMod 2)) => f.hom oneM) hπ
  change detector.hom
    ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M))).hom oneM) =
      detectorAdd oneM at hd
  exact (congrArg (fun e => (detector.hom e).down) hξ).trans
    ((congrArg ULift.down hd).trans (map_natCast reduceRing 1))

private lemma coordinate : coordinateHom ζ = 1 := by
  have hE := congrArg
    (fun f : AddCommGrpCat.of (Ext.{1} Q M 1) ⟶ AddCommGrpCat.of (Ext.{1} Q M 1) =>
      f.hom ξ) E.inv_hom_id
  have hζ : E.hom.hom ζ = ξ := hE
  change (detector.hom
    ((quotientExtOneIso.{0, 1} ℤ M 2 regular_two).hom.hom (E.hom.hom ζ))).down = 1
  rw [hζ]
  exact ext_coordinate

private lemma ζ_ne_zero : ζ ≠ 0 := by
  intro h
  have hz : coordinateHom ζ = 0 := by rw [h, map_zero]
  exact (by decide : (1 : ZMod 2) ≠ 0) (coordinate.symm.trans hz)

private lemma ξ_ne_zero : ξ ≠ 0 := by
  intro h
  have hz : ζ = 0 := by
    change E.inv.hom ξ = 0
    rw [h, map_zero]
  exact ζ_ne_zero hz

private lemma scalar_value (r : ℤ) :
    (NatTrans.rightDerived (r • 𝟙 F) 1).app M ζ = r • ζ := by
  rw [NatTrans.rightDerived_smul ℤ r (𝟙 F) 1, NatTrans.rightDerived_id,
    NatTrans.app_smul, NatTrans.id_app]
  change (r • (𝟙 ((F.rightDerived 1).obj M))).hom ζ = r • ζ
  rw [AddCommGrpCat.hom_zsmul]
  rfl

private lemma comparison_ζ : comparison.hom.hom ζ =
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M))).hom oneM := by
  have hE := congrArg
    (fun f : AddCommGrpCat.of (Ext.{1} Q M 1) ⟶ AddCommGrpCat.of (Ext.{1} Q M 1) =>
      f.hom ξ) E.inv_hom_id
  have hζ : E.hom.hom ζ = ξ := hE
  change (quotientExtOneIso.{0, 1} ℤ M 2 regular_two).hom.hom (E.hom.hom ζ) = _
  rw [hζ]
  exact quotientExtOneIso_class ℤ M 2 regular_two oneM

private lemma two_ζ_zero : (2 : ℤ) • ζ = 0 := by
  have ha : coefficientRightAction ℤ 2 M oneM = (2 : ℤ) • oneM := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    change (1 : ZMod 6) * (2 : ZMod 6) = (2 : ℤ) • (1 : ZMod 6)
    decide
  have hc := congrArg
    (fun f : AddCommGrpCat.of M ⟶ coefficientRightCokernel ℤ 2 M => f.hom oneM)
    (cokernel.condition (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M)))
  change (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M))).hom
    (coefficientRightAction ℤ 2 M oneM) = 0 at hc
  rw [ha, map_zsmul] at hc
  have h : comparison.hom.hom ((2 : ℤ) • ζ) = 0 := by
    rw [map_zsmul, comparison_ζ]
    exact hc
  apply comparison.addCommGroupIsoToAddEquiv.injective
  exact h.trans comparison.hom.hom.map_zero.symm

private lemma three_ζ : (3 : ℤ) • ζ = ζ := by
  change ((1 : ℤ) + 2) • ζ = ζ
  rw [add_smul, one_smul, two_ζ_zero, add_zero]

private lemma scalar_coordinate (r : ℤ) :
    coordinateHom ((NatTrans.rightDerived (r • 𝟙 F) 1).app M ζ) = r • (1 : ZMod 2) := by
  rw [scalar_value, map_zsmul, coordinate]

private lemma scalar_transformation_eq_coefficient_map (r : ℤ) :
    (NatTrans.rightDerived (r • 𝟙 F) 1).app M =
      (F.rightDerived 1).map (r • 𝟙 M) := by
  rw [NatTrans.rightDerived_smul ℤ r (𝟙 F) 1, NatTrans.rightDerived_id,
    NatTrans.app_smul, NatTrans.id_app, CategoryTheory.Functor.map_zsmul,
    CategoryTheory.Functor.map_id]

example : ξ ≠ 0 ∧ ζ ≠ 0 := ⟨ξ_ne_zero, ζ_ne_zero⟩

example : coordinateHom ζ = 1 := coordinate

example : (NatTrans.rightDerived ((2 : ℤ) • 𝟙 F) 1).app M ζ = 0 :=
  (scalar_value 2).trans two_ζ_zero

example : (NatTrans.rightDerived ((3 : ℤ) • 𝟙 F) 1).app M ζ = ζ :=
  (scalar_value 3).trans three_ζ

example : ξ + ξ = 0 := by
  have hz : ζ + ζ = 0 := by simpa only [two_smul] using two_ζ_zero
  have hE := congrArg
    (fun f : AddCommGrpCat.of (Ext.{1} Q M 1) ⟶ AddCommGrpCat.of (Ext.{1} Q M 1) =>
      f.hom ξ) E.inv_hom_id
  have hζ : E.hom.hom ζ = ξ := hE
  have h := congrArg E.hom.hom hz
  rw [map_add, map_zero, hζ] at h
  exact h

example : coordinateHom ((NatTrans.rightDerived ((3 : ℤ) • 𝟙 F) 1).app M ζ) = 1 := by
  rw [scalar_coordinate]
  decide

example : coordinateHom ((NatTrans.rightDerived ((2 : ℤ) • 𝟙 F) 1).app M ζ) = 0 := by
  rw [scalar_coordinate]
  decide

example : coordinateHom ((F.rightDerived 1).map ((3 : ℤ) • 𝟙 M) ζ) = 1 := by
  rw [← scalar_transformation_eq_coefficient_map]
  rw [scalar_coordinate]
  decide

example : coordinateHom ((F.rightDerived 1).map ((2 : ℤ) • 𝟙 M) ζ) = 0 := by
  rw [← scalar_transformation_eq_coefficient_map]
  rw [scalar_coordinate]
  decide

example : coordinateHom
    (((NatTrans.rightDerivedHomLinearMap ℤ (F := F) (G := F) 1)
      (𝟙 F + 𝟙 F)).app M ζ) = 0 := by
  change coordinateHom ((NatTrans.rightDerived (𝟙 F + 𝟙 F) 1).app M ζ) = 0
  simp only [NatTrans.rightDerived_add, NatTrans.rightDerived_id, NatTrans.app_add,
    NatTrans.id_app]
  change coordinateHom (ζ + ζ) = 0
  rw [map_add, coordinate]
  decide

example : (NatTrans.rightDerivedHomLinearMap ℤ (F := F) (G := F) 1)
    ((3 : ℤ) • 𝟙 F) = (3 : ℤ) • 𝟙 (F.rightDerived 1) := by
  change NatTrans.rightDerived ((3 : ℤ) • 𝟙 F) 1 = _
  rw [NatTrans.rightDerived_smul ℤ, NatTrans.rightDerived_id]

end MathlibExtTest.RightDerivedScalarExt
