/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ConstantSliceModuleRestriction
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! The two transported actions use integer scalars on a nonconstant pair of residue values. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace ConstantSliceModuleRestrictionTest

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

local instance (X : Type) : (Over.star X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

local instance (A : Type) [CommRing A] : CommRingObj (C := Type) A where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := by ext p; exact _root_.mul_comm p.2 p.1

private abbrev R : CommRingObjCat Type := ⟨ℤ⟩
private abbrev S : CommRingObjCat Type := ⟨ZMod 5⟩
private abbrev s := (CommRingObjCat.forget₂RingObjCat Type).obj S
private abbrev M := ModuleObjCat.regular s.X
private abbrev coeff := Int.castRingHom (ZMod 5)
private def α : R ⟶ S where
  hom := ↾coeff
  isRingHom :=
    { toIsAddMonHom :=
        { zero_hom := by ext; exact coeff.map_zero
          add_hom := by ext p; exact coeff.map_add p.1 p.2 }
      toIsMonHom :=
        { one_hom := by ext; exact coeff.map_one
          mul_hom := by ext p; exact coeff.map_mul p.1 p.2 } }

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private abbrev U := Over.star Bool
private abbrev P := Over.pullback f
private abbrev RY := U.mapCommRingObj.obj R
private abbrev SY := U.mapCommRingObj.obj S
private abbrev rY := (CommRingObjCat.forget₂RingObjCat (Over Bool)).obj RY
private abbrev sY := (CommRingObjCat.forget₂RingObjCat (Over Bool)).obj SY
private abbrev MY : ModuleObjCat SY.X := (U.mapModuleObj s).obj M
private abbrev αY := U.mapCommRingObj.map α
private abbrev αP := P.mapCommRingObj.map αY
private abbrev L : ModuleObjCat (P.mapCommRingObj.obj RY).X :=
  (P.mapModuleObj rY).obj ((ModuleObjCat.restrictScalars αY.hom).obj MY)
private abbrev N : ModuleObjCat (P.mapCommRingObj.obj RY).X :=
  (ModuleObjCat.restrictScalars αP.hom).obj ((P.mapModuleObj sY).obj MY)
private abbrev cmp := Over.constantModulePullbackRestrictIso f α M
private abbrev probe := P.obj (U.obj Bool)
private abbrev output := P.obj (U.obj (ZMod 5))

private def scalar : Bool ⟶ ℤ := ↾fun b ↦ if b then 9 else 7
private def value : Bool ⟶ ZMod 5 := ↾fun b ↦ if b then 3 else 2
private def action : Bool ⟶ ZMod 5 := lift (scalar ≫ α.hom) value ≫ γ[s.X,M.X]
private def leftPath : probe ⟶ output :=
  lift (P.map (U.map scalar)) (P.map (U.map value)) ≫
    γ[(P.mapCommRingObj.obj RY).X,L.X] ≫ cmp.1.hom.hom
private def rightPath : probe ⟶ output :=
  lift (P.map (U.map scalar)) (P.map (U.map value)) ≫ γ[(P.mapCommRingObj.obj RY).X,N.X]

private theorem actionY :
    lift ((U.map scalar) ≫ αY.hom) (U.map value) ≫ γ[SY.X,MY.X] = U.map action := by
  have scalarY : (U.map scalar) ≫ αY.hom = U.map (scalar ≫ α.hom) :=
    (U.map_comp scalar (α.hom : ℤ ⟶ ZMod 5)).symm
  rw [scalarY]
  change lift (U.map (scalar ≫ α.hom)) (U.map value) ≫
    Functor.LaxMonoidal.μ U _ _ ≫ U.map γ[s.X,M.X] = _
  rw [Functor.Monoidal.lift_μ_assoc]
  exact (U.map_comp (lift (scalar ≫ α.hom) value) (γ[s.X,M.X] : ZMod 5 ⊗ ZMod 5 ⟶ _)).symm

private theorem leftPath_eq : leftPath = P.map (U.map action) := by
  let act : SY.X ⊗ MY.X ⟶ MY.X := γ[SY.X,MY.X]
  let ri : RY.X ⟶ SY.X := αY.hom
  let r : U.obj Bool ⟶ RY.X := U.map scalar
  let x : U.obj Bool ⟶ MY.X := U.map value
  let tensorator := Functor.LaxMonoidal.μ P RY.X MY.X
  let pair := lift (P.map r) (P.map x)
  let step := P.map ((ri ▷ MY.X) ≫ act)
  have y : lift r x ≫ ((ri ▷ MY.X) ≫ act) = U.map action :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ act) (lift_whiskerRight r x ri)).trans actionY)
  change (pair ≫ tensorator ≫ step) ≫ 𝟙 (P.obj MY.X) = _
  calc
    _ = pair ≫ tensorator ≫ step := Category.comp_id _
    _ = (pair ≫ tensorator) ≫ step := (Category.assoc _ _ _).symm
    _ = P.map (lift r x) ≫ step := congrArg (· ≫ step) (Functor.Monoidal.lift_μ P r x)
    _ = _ := (P.map_comp (lift r x) ((ri ▷ MY.X) ≫ act)).symm.trans (congrArg P.map y)

private theorem rightPath_eq : rightPath = P.map (U.map action) := by
  let act : SY.X ⊗ MY.X ⟶ MY.X := γ[SY.X,MY.X]
  let ri : RY.X ⟶ SY.X := αY.hom
  let r : U.obj Bool ⟶ RY.X := U.map scalar
  let x : U.obj Bool ⟶ MY.X := U.map value
  let tensorator := Functor.LaxMonoidal.μ P SY.X MY.X
  let step := P.map act
  change lift (P.map r) (P.map x) ≫ (P.map ri ▷ P.obj MY.X) ≫ tensorator ≫ step = _
  have coord : lift (P.map r) (P.map x) ≫ (P.map ri ▷ P.obj MY.X) =
      lift (P.map (r ≫ ri)) (P.map x) :=
    (lift_whiskerRight (P.map r) (P.map x) (P.map ri)).trans
      (congrArg (fun a ↦ lift a (P.map x)) (P.map_comp r ri).symm)
  rw [reassoc_of% coord, Functor.Monoidal.lift_μ_assoc]
  exact (P.map_comp (lift (r ≫ ri) x) act).symm.trans (congrArg P.map actionY)

private def point (label : Fin 3) (b : Bool) : PUnit ⟶ probe.left :=
  pullback.lift (Limits.prod.lift ((↾fun _ : PUnit ↦ label) ≫ f) (↾fun _ : PUnit ↦ b))
    (↾fun _ : PUnit ↦ label) (by
    let first : PUnit ⟶ Bool := (↾fun _ : PUnit ↦ label) ≫ f
    let second : PUnit ⟶ Bool := ↾fun _ ↦ b
    exact (congrArg (fun p : (U.obj Bool).left ⟶ Bool ↦ Limits.prod.lift first second ≫ p)
      (Over.star_obj_hom Bool Bool)).trans (Limits.prod.lift_fst first second))

private abbrev pulledFiber : output.left ⟶ ZMod 5 :=
  pullback.fst (U.obj (ZMod 5)).hom f ≫ Limits.prod.snd

private theorem read (label : Fin 3) (b : Bool) :
    point label b ≫ (P.map (U.map action)).left ≫ pulledFiber = (↾fun _ ↦ action b) := by
  have mapFst : (P.map (U.map action)).left ≫ pullback.fst (U.obj (ZMod 5)).hom f =
      pullback.fst (U.obj Bool).hom f ≫ (U.map action).left := pullback.lift_fst _ _ _
  have mapSnd : (U.map action).left ≫ (Limits.prod.snd : (U.obj (ZMod 5)).left ⟶ ZMod 5) =
      (Limits.prod.snd : (U.obj Bool).left ⟶ Bool) ≫ action := Limits.prod.map_snd _ _
  have pointFst : point label b ≫ pullback.fst (U.obj Bool).hom f =
      Limits.prod.lift ((↾fun _ : PUnit ↦ label) ≫ f) (↾fun _ : PUnit ↦ b) :=
    pullback.lift_fst _ _ _
  let fiber : (U.obj (ZMod 5)).left ⟶ ZMod 5 := Limits.prod.snd
  let probeFiber : (U.obj Bool).left ⟶ Bool := Limits.prod.snd
  change point label b ≫ (P.map (U.map action)).left ≫
    pullback.fst (U.obj (ZMod 5)).hom f ≫ fiber = _
  calc
    _ = point label b ≫ pullback.fst (U.obj Bool).hom f ≫ (U.map action).left ≫ fiber :=
      congrArg (point label b ≫ ·) ((reassoc_of% mapFst) fiber)
    _ = point label b ≫ pullback.fst (U.obj Bool).hom f ≫ probeFiber ≫ action :=
      congrArg (fun q ↦ point label b ≫ pullback.fst (U.obj Bool).hom f ≫ q) mapSnd
    _ = _ := ((reassoc_of% pointFst) (probeFiber ≫ action)).trans
      (Limits.prod.lift_snd_assoc ((↾fun _ : PUnit ↦ label) ≫ f) (↾fun _ : PUnit ↦ b) action)

-- Each action is read from its own transport formula, not from the comparison's linearity.
example : (point 2 true ≫ leftPath.left ≫ pulledFiber) PUnit.unit = (2 : ZMod 5) ∧
    (point 2 true ≫ rightPath.left ≫ pulledFiber) PUnit.unit = (2 : ZMod 5) ∧
    (point 0 false ≫ leftPath.left ≫ pulledFiber) PUnit.unit = (4 : ZMod 5) ∧
    (point 0 false ≫ rightPath.left ≫ pulledFiber) PUnit.unit = (4 : ZMod 5) := by
  rw [leftPath_eq, rightPath_eq, read, read]
  decide

example : (point 2 true ≫ leftPath.left ≫ output.hom) PUnit.unit = (2 : Fin 3) ∧
    (point 2 true ≫ rightPath.left ≫ output.hom) PUnit.unit = (2 : Fin 3) ∧
    (point 0 false ≫ leftPath.left ≫ output.hom) PUnit.unit = (0 : Fin 3) ∧
    (point 0 false ≫ rightPath.left ≫ output.hom) PUnit.unit = (0 : Fin 3) := by
  have base (label : Fin 3) (b : Bool) :
      point label b ≫ probe.hom = (↾fun _ : PUnit ↦ label) := pullback.lift_snd _ _ _
  rw [Over.w leftPath, Over.w rightPath, base, base]
  exact ⟨rfl, rfl, rfl, rfl⟩

end ConstantSliceModuleRestrictionTest
