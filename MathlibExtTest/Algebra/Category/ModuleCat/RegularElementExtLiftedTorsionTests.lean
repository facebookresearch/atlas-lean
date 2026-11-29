/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtNaturality
import Mathlib.Algebra.Module.Opposite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic

/-!
# Lifted nonflat coefficients in the principal-quotient Ext comparison

For the regular element two in the integers, the right coefficients `ZMod 6` and `ZMod 2`
are nonflat. Both are lifted from universe zero to universe two. Their first Ext classes
represented by one are nonzero; coefficient reduction sends the source class to the target
class and gives the same coordinate along the comparison and inverse-comparison routes.

The coefficient detector also lives in universe two. The projective-dimension bound gives
vanishing of every higher Ext class with these actual torsion coefficients.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits ModuleCat.RegularElement

noncomputable section
set_option autoImplicit false

namespace RegularElementExtLiftedTorsionTests

private instance : Module ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ :=
  Module.compHom _ (Int.castRingHom (ZMod 6)).op

private instance : Module ℤᵐᵒᵖ (ZMod 2)ᵐᵒᵖ :=
  Module.compHom _ (Int.castRingHom (ZMod 2)).op

private abbrev N6 : ModuleCat.{0} ℤᵐᵒᵖ := ModuleCat.of ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ
private abbrev N2 : ModuleCat.{0} ℤᵐᵒᵖ := ModuleCat.of ℤᵐᵒᵖ (ZMod 2)ᵐᵒᵖ
private abbrev L := ModuleCat.uliftFunctor.{2, 0} ℤᵐᵒᵖ
private abbrev M6 : ModuleCat.{2} ℤᵐᵒᵖ := L.obj N6
private abbrev M2 : ModuleCat.{2} ℤᵐᵒᵖ := L.obj N2

private lemma regular_two : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def reduceRing : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) _

private def reduceCoefficient : N6 ⟶ N2 :=
  ModuleCat.ofHom
    { toFun m := MulOpposite.op (reduceRing m.unop)
      map_add' x y := by
        apply MulOpposite.unop_injective
        exact reduceRing.map_add x.unop y.unop
      map_smul' r m := by
        apply MulOpposite.unop_injective
        change reduceRing (m.unop * (r.unop : ZMod 6)) =
          reduceRing m.unop * (r.unop : ZMod 2)
        rw [map_mul, map_intCast] }

private def one6 : M6 := ULift.up (MulOpposite.op (1 : ZMod 6))
private def one2 : M2 := ULift.up (MulOpposite.op (1 : ZMod 2))

private def detector6Add : M6 →+ ULift.{2} (ZMod 2) where
  toFun m := ULift.up (reduceRing m.down.unop)
  map_zero' := by apply ULift.ext; exact reduceRing.map_zero
  map_add' x y := by apply ULift.ext; exact reduceRing.map_add _ _

private def detector2Add : M2 →+ ULift.{2} (ZMod 2) where
  toFun m := ULift.up m.down.unop
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma detector6_action :
    AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6) ≫
      AddCommGrpCat.ofHom detector6Add = 0 := by
  apply AddCommGrpCat.ext
  intro m
  apply ULift.ext
  change reduceRing (m.down.unop * (2 : ZMod 6)) = 0
  rw [map_mul]
  have htwo : reduceRing (2 : ZMod 6) = 0 :=
    (map_natCast reduceRing 2).trans (by decide)
  rw [htwo, mul_zero]

private lemma detector2_action :
    AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M2) ≫
      AddCommGrpCat.ofHom detector2Add = 0 := by
  apply AddCommGrpCat.ext
  intro m
  apply ULift.ext
  change m.down.unop * (2 : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 by decide, mul_zero]

private def detector6 : coefficientRightCokernel ℤ 2 M6 ⟶
    AddCommGrpCat.of (ULift.{2} (ZMod 2)) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))
    (AddCommGrpCat.ofHom detector6Add) detector6_action

private def detector2 : coefficientRightCokernel ℤ 2 M2 ⟶
    AddCommGrpCat.of (ULift.{2} (ZMod 2)) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M2))
    (AddCommGrpCat.ofHom detector2Add) detector2_action

private def α : Ext.{2} (quotient.{0, 2} ℤ 2) M6 1 :=
  quotientExtOneClass.{0, 2} ℤ M6 2 regular_two one6

private def β : Ext.{2} (quotient.{0, 2} ℤ 2) M2 1 :=
  quotientExtOneClass.{0, 2} ℤ M2 2 regular_two one2

private lemma α_coordinate :
    (detector6.hom ((quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).hom.hom α)).down = 1 := by
  have hx : (quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).hom.hom α =
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))).hom one6 :=
    quotientExtOneIso_class ℤ M6 2 regular_two one6
  have hd := ConcreteCategory.congr_hom
    (cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))
      (AddCommGrpCat.ofHom detector6Add) detector6_action) one6
  exact (congrArg (fun c => (detector6.hom c).down) hx).trans
    ((congrArg ULift.down hd).trans (map_natCast reduceRing 1))

private lemma β_coordinate :
    (detector2.hom ((quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).hom.hom β)).down = 1 := by
  have hx : (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).hom.hom β =
      (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M2))).hom one2 :=
    quotientExtOneIso_class ℤ M2 2 regular_two one2
  have hd := ConcreteCategory.congr_hom
    (cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M2))
      (AddCommGrpCat.ofHom detector2Add) detector2_action) one2
  exact (congrArg (fun c => (detector2.hom c).down) hx).trans (congrArg ULift.down hd)

example : α ≠ 0 := by
  intro h
  have hv := α_coordinate
  rw [h, map_zero, map_zero] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

example : β ≠ 0 := by
  intro h
  have hv := β_coordinate
  rw [h, map_zero, map_zero] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

private lemma coefficient_value : (L.map reduceCoefficient).hom one6 = one2 := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  exact map_natCast reduceRing 1

example : (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).hom.hom
    (((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom α) =
      (coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient)).hom
        ((quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).hom.hom α) := by
  have hn := (quotientExtOneFunctorIsoAt.{0, 2, 0} ℤ 2 regular_two).hom.naturality
    reduceCoefficient
  change (extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient) ≫
      (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).hom =
    (quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).hom ≫
      coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient) at hn
  have hx := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hn) α
  change (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).hom.hom
      (((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom α) =
    (coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient)).hom
      ((quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).hom.hom α) at hx
  exact hx

private lemma mapped_class :
    ((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom α = β := by
  let E := quotientExtOneIso.{0, 2} ℤ M2 2 regular_two
  have hinj : Function.Injective E.hom.hom := by
    intro x y h
    exact (ConcreteCategory.congr_hom E.hom_inv_id x).symm.trans
      ((congrArg E.inv.hom h).trans (ConcreteCategory.congr_hom E.hom_inv_id y))
  apply hinj
  have hn := ConcreteCategory.congr_hom
    (quotientExtOneIso_naturality ℤ 2 regular_two (L.map reduceCoefficient)) α
  have hα := quotientExtOneIso_class ℤ M6 2 regular_two one6
  have hβ := quotientExtOneIso_class ℤ M2 2 regular_two one2
  have hp := ConcreteCategory.congr_hom
    (coefficientRightCokernelMap_π ℤ 2 (L.map reduceCoefficient)) one6
  have hm := congrArg (coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient)).hom hα
  have he := congrArg
    (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M2))).hom coefficient_value
  have hv := hp.trans (he.trans hβ.symm)
  exact hn.trans (hm.trans hv)

example :
    (detector2.hom ((quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).hom.hom
      (((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom α))).down =
        1 := by rw [mapped_class]; exact β_coordinate

example : (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).inv.hom
    ((coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient)).hom
      ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))).hom one6)) = β := by
  have hn := (quotientExtOneFunctorIsoAt.{0, 2, 0} ℤ 2 regular_two).inv.naturality
    reduceCoefficient
  change coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient) ≫
      (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).inv =
    (quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).inv ≫
      (extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient) at hn
  have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hn)
    ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))).hom one6)
  have he : (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).inv.hom
      ((coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient)).hom
        ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))).hom one6)) =
      ((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom α := by
    change (quotientExtOneIso.{0, 2} ℤ M2 2 regular_two).inv.hom
        ((coefficientRightCokernelMap ℤ 2 (L.map reduceCoefficient)).hom
          ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))).hom one6)) =
      ((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom
        ((quotientExtOneIso.{0, 2} ℤ M6 2 regular_two).inv.hom
          ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M6))).hom one6)) at h
    exact h.trans (congrArg
      ((extFunctorObj (quotient.{0, 2} ℤ 2) 1).map (L.map reduceCoefficient)).hom
      (quotientExtOneIso_inv_mk ℤ M6 2 regular_two one6))
  exact he.trans mapped_class

example : ∀ e : Ext.{2} (quotient.{0, 2} ℤ 2) M6 2, e = 0 := by
  letI := quotient_hasProjectiveDimensionLE_one.{0, 2} ℤ 2 regular_two
  intro e
  exact e.eq_zero_of_hasProjectiveDimensionLT 2 (by decide)

example : ∀ n : ℕ, 2 ≤ n → ∀ e : Ext.{2} (quotient.{0, 2} ℤ 2) M2 n, e = 0 := by
  letI := quotient_hasProjectiveDimensionLE_one.{0, 2} ℤ 2 regular_two
  intro n hn e
  exact e.eq_zero_of_hasProjectiveDimensionLT 2 hn

example : ¬ Module.Flat ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ := by
  intro h
  letI := h
  letI : Module.IsTorsionFree ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ := Module.Flat.isTorsionFree
  have hz : (6 : ℤᵐᵒᵖ) • (MulOpposite.op (1 : ZMod 6)) = 0 := by
    apply MulOpposite.unop_injective
    change (1 : ZMod 6) * 6 = 0
    decide
  have hn : (6 : ℤᵐᵒᵖ) ≠ 0 := by
    intro hzero
    have hi := congrArg MulOpposite.unop hzero
    exact (by decide : (6 : ℤ) ≠ 0) hi
  have hc := (smul_eq_zero.mp hz).resolve_left hn
  have hi := congrArg MulOpposite.unop hc
  exact (by decide : (1 : ZMod 6) ≠ 0) hi

example : ¬ Module.Flat ℤᵐᵒᵖ (ZMod 2)ᵐᵒᵖ := by
  intro h
  letI := h
  letI : Module.IsTorsionFree ℤᵐᵒᵖ (ZMod 2)ᵐᵒᵖ := Module.Flat.isTorsionFree
  have hz : (2 : ℤᵐᵒᵖ) • (MulOpposite.op (1 : ZMod 2)) = 0 := by
    apply MulOpposite.unop_injective
    change (1 : ZMod 2) * 2 = 0
    decide
  have hn : (2 : ℤᵐᵒᵖ) ≠ 0 := by
    intro hzero
    have hi := congrArg MulOpposite.unop hzero
    exact (by decide : (2 : ℤ) ≠ 0) hi
  have hc := (smul_eq_zero.mp hz).resolve_left hn
  have hi := congrArg MulOpposite.unop hc
  exact (by decide : (1 : ZMod 2) ≠ 0) hi

end RegularElementExtLiftedTorsionTests
