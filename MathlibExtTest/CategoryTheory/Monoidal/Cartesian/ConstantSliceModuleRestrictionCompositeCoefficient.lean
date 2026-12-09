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

/-!
On the actual pullback of a constant module, a signed integer scalar can survive reduction
modulo six but die under the second coefficient map to residues modulo three. Another scalar
survives both steps. The direct and staged comparisons act on the same original fibers.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace ConstantSliceModuleCompositeCoefficientTest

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

private abbrev ring (A : Type) [CommRing A] : CommRingObjCat Type := ⟨A⟩

private def ringMap {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) : ring A ⟶ ring B where
  hom := ↾h
  isRingHom :=
    { toIsAddMonHom :=
        { zero_hom := by ext; exact h.map_zero
          add_hom := by ext p; exact h.map_add p.1 p.2 }
      toIsMonHom :=
        { one_hom := by ext; exact h.map_one
          mul_hom := by ext p; exact h.map_mul p.1 p.2 } }

private abbrev alpha := ringMap (Int.castRingHom (ZMod 6))
private abbrev beta := ringMap (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3))
private abbrev composite := alpha ≫ beta

private def f : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private abbrev U := Over.star Bool
private abbrev P := Over.pullback f
private abbrev out (A : Type) := P.obj (U.obj A)
private abbrev probe := out Bool
private abbrev pulled {A : Type} (q : Bool ⟶ A) : probe ⟶ out A := P.map (U.map q)

private abbrev oldRing (A : Type) [CommRing A] := U.mapCommRingObj.obj (ring A)
private abbrev oldScalars (A : Type) [CommRing A] :=
  (CommRingObjCat.forget₂RingObjCat (Over Bool)).obj (oldRing A)
private abbrev newRing (A : Type) [CommRing A] := P.mapCommRingObj.obj (oldRing A)
private abbrev scalars (A : Type) [CommRing A] := (CommRingObjCat.forget₂RingObjCat Type).obj (ring A)
private abbrev reg (A : Type) [CommRing A] := ModuleObjCat.regular (scalars A).X
private abbrev oldModule (A : Type) [CommRing A] : ModuleObjCat (oldRing A).X :=
  (U.mapModuleObj (scalars A)).obj (reg A)

section

variable {A B : Type} [CommRing A] [CommRing B]

private abbrev oldMap (a : ring A ⟶ ring B) := U.mapCommRingObj.map a
private abbrev newMap (a : ring A ⟶ ring B) := P.mapCommRingObj.map (oldMap a)
private abbrev before (a : ring A ⟶ ring B) : ModuleObjCat (newRing A).X :=
  (P.mapModuleObj (oldScalars A)).obj ((ModuleObjCat.restrictScalars (oldMap a).hom).obj (oldModule B))
private abbrev after (a : ring A ⟶ ring B) : ModuleObjCat (newRing A).X :=
  (ModuleObjCat.restrictScalars (newMap a).hom).obj ((P.mapModuleObj (oldScalars B)).obj (oldModule B))

private def inputAction (a : ring A ⟶ ring B) (s : Bool ⟶ A) (v : Bool ⟶ B) : Bool ⟶ B :=
  lift (s ≫ a.hom) v ≫ γ[(scalars B).X,(reg B).X]

private def leftPath (a : ring A ⟶ ring B) (s : probe ⟶ out A) (v : Bool ⟶ B) : probe ⟶ out B :=
  lift s (pulled v) ≫ γ[(newRing A).X,(before a).X] ≫
    (Over.constantModulePullbackRestrictIso f a (reg B)).1.hom.hom

private def rightPath (a : ring A ⟶ ring B) (s : probe ⟶ out A) (v : Bool ⟶ B) : probe ⟶ out B :=
  lift s (pulled v) ≫ γ[(newRing A).X,(after a).X]

private theorem old_action (a : ring A ⟶ ring B) (s : Bool ⟶ A) (v : Bool ⟶ B) :
    lift ((U.map s) ≫ (oldMap a).hom) (U.map v) ≫ γ[(oldRing B).X,(oldModule B).X] =
      U.map (inputAction a s v) := by
  have scalarY : U.map s ≫ (oldMap a).hom = U.map (s ≫ a.hom) :=
    (U.map_comp s (a.hom : A ⟶ B)).symm
  rw [scalarY]
  change lift (U.map (s ≫ a.hom)) (U.map v) ≫
    Functor.LaxMonoidal.μ U _ _ ≫ U.map γ[(scalars B).X,(reg B).X] = _
  rw [Functor.Monoidal.lift_μ_assoc]
  exact (U.map_comp (lift (s ≫ a.hom) v) (γ[(scalars B).X,(reg B).X] : B ⊗ B ⟶ B)).symm

private theorem left_compute (a : ring A ⟶ ring B) (s : Bool ⟶ A) (v : Bool ⟶ B) :
    leftPath a (pulled s) v = pulled (inputAction a s v) := by
  let act : (oldRing B).X ⊗ (oldModule B).X ⟶ (oldModule B).X :=
    γ[(oldRing B).X,(oldModule B).X]
  let ri : (oldRing A).X ⟶ (oldRing B).X := (oldMap a).hom
  let x : U.obj Bool ⟶ (oldModule B).X := U.map v
  let t : U.obj Bool ⟶ (oldRing A).X := U.map s
  let tensorator := Functor.LaxMonoidal.μ P (oldRing A).X (oldModule B).X
  let pair := lift (P.map t) (P.map x)
  let step := P.map ((ri ▷ (oldModule B).X) ≫ act)
  have atOld : lift t x ≫ ((ri ▷ (oldModule B).X) ≫ act) = U.map (inputAction a s v) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ act) (lift_whiskerRight t x ri)).trans (old_action a s v))
  change (pair ≫ tensorator ≫ step) ≫ 𝟙 (P.obj (oldModule B).X) = _
  calc
    _ = pair ≫ tensorator ≫ step := Category.comp_id _
    _ = (pair ≫ tensorator) ≫ step := (Category.assoc _ _ _).symm
    _ = P.map (lift t x) ≫ step := congrArg (· ≫ step) (Functor.Monoidal.lift_μ P t x)
    _ = _ := (P.map_comp (lift t x) ((ri ▷ (oldModule B).X) ≫ act)).symm.trans
      (congrArg P.map atOld)

private theorem right_compute (a : ring A ⟶ ring B) (s : Bool ⟶ A) (v : Bool ⟶ B) :
    rightPath a (pulled s) v = pulled (inputAction a s v) := by
  let act : (oldRing B).X ⊗ (oldModule B).X ⟶ (oldModule B).X :=
    γ[(oldRing B).X,(oldModule B).X]
  let ri : (oldRing A).X ⟶ (oldRing B).X := (oldMap a).hom
  let x : U.obj Bool ⟶ (oldModule B).X := U.map v
  let t : U.obj Bool ⟶ (oldRing A).X := U.map s
  let tensorator := Functor.LaxMonoidal.μ P (oldRing B).X (oldModule B).X
  let step := P.map act
  change lift (P.map t) (P.map x) ≫ (P.map ri ▷ P.obj (oldModule B).X) ≫ tensorator ≫ step = _
  have coord : lift (P.map t) (P.map x) ≫ (P.map ri ▷ P.obj (oldModule B).X) =
      lift (P.map (t ≫ ri)) (P.map x) :=
    (lift_whiskerRight (P.map t) (P.map x) (P.map ri)).trans
      (congrArg (fun q ↦ lift q (P.map x)) (P.map_comp t ri).symm)
  rw [reassoc_of% coord, Functor.Monoidal.lift_μ_assoc]
  exact (P.map_comp (lift (t ≫ ri) x) act).symm.trans (congrArg P.map (old_action a s v))

end

private def point (label : Fin 3) : PUnit ⟶ probe.left :=
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let y := x ≫ f
  pullback.lift (Limits.prod.lift y y) x (by
    exact (congrArg (fun p : (U.obj Bool).left ⟶ Bool ↦ Limits.prod.lift y y ≫ p)
      (Over.star_obj_hom Bool Bool)).trans (Limits.prod.lift_fst y y))

private abbrev pulledFiber (A : Type) : (out A).left ⟶ A :=
  pullback.fst (U.obj A).hom f ≫ Limits.prod.snd

private def readAt {A : Type} (path : probe ⟶ out A) (label : Fin 3) : A × Fin 3 :=
  ((point label ≫ path.left ≫ pulledFiber A) PUnit.unit,
    (point label ≫ path.left ≫ (out A).hom) PUnit.unit)

private def readBoth {A : Type} (path : probe ⟶ out A) : (A × Fin 3) × (A × Fin 3) :=
  (readAt path 1, readAt path 2)

private theorem read_pulled {A : Type} (q : Bool ⟶ A) (label : Fin 3) :
    readAt (pulled q) label = (q (f label), label) := by
  let x : PUnit ⟶ Fin 3 := ↾fun _ ↦ label
  let y := x ≫ f
  have first : point label ≫ pullback.fst (U.obj Bool).hom f = Limits.prod.lift y y :=
    pullback.lift_fst _ _ _
  have second : point label ≫ probe.hom = x := pullback.lift_snd _ _ _
  have mapFst : (pulled q).left ≫ pullback.fst (U.obj A).hom f =
      pullback.fst (U.obj Bool).hom f ≫ (U.map q).left := pullback.lift_fst _ _ _
  let fiber : (U.obj A).left ⟶ A := Limits.prod.snd
  let probeFiber : (U.obj Bool).left ⟶ Bool := Limits.prod.snd
  have mapSnd : (U.map q).left ≫ fiber = probeFiber ≫ q := Limits.prod.map_snd (𝟙 _) q
  apply Prod.ext
  · change (point label ≫ (pulled q).left ≫ pullback.fst (U.obj A).hom f ≫ fiber) PUnit.unit = _
    have read : point label ≫ (pulled q).left ≫ pullback.fst (U.obj A).hom f ≫ fiber = y ≫ q := by
      calc
        _ = point label ≫ pullback.fst (U.obj Bool).hom f ≫ (U.map q).left ≫ fiber :=
          congrArg (point label ≫ ·) ((reassoc_of% mapFst) fiber)
        _ = point label ≫ pullback.fst (U.obj Bool).hom f ≫ probeFiber ≫ q :=
          congrArg (fun t ↦ point label ≫ pullback.fst (U.obj Bool).hom f ≫ t) mapSnd
        _ = _ := ((reassoc_of% first) (probeFiber ≫ q)).trans (Limits.prod.lift_snd_assoc y y q)
    exact congrArg (fun h : PUnit ⟶ A ↦ h PUnit.unit) read
  · change (point label ≫ (pulled q).left ≫ (out A).hom) PUnit.unit = _
    rw [Over.w, second]
    rfl

private theorem read_values {A : Type} (q : Bool ⟶ A) :
    readBoth (pulled q) = ((q (f 1), 1), (q (f 2), 2)) :=
  Prod.ext (read_pulled q 1) (read_pulled q 2)

private def integers : Bool ⟶ ℤ := ↾fun b ↦ if b then -3 else -4
private def valuesSix : Bool ⟶ ZMod 6 := ↾fun b ↦ if b then -1 else -2
private def valuesThree : Bool ⟶ ZMod 3 := ↾fun b ↦ if b then -2 else -1

private def moduloSix : probe ⟶ out (ZMod 6) := pulled integers ≫ (newMap alpha).hom
private def moduloThree : probe ⟶ out (ZMod 3) := moduloSix ≫ (newMap beta).hom

private theorem first_step {A B : Type} [CommRing A] [CommRing B]
    (s : Bool ⟶ A) (a : ring A ⟶ ring B) :
    pulled s ≫ (newMap a).hom = pulled (s ≫ a.hom) := by
  change P.map (U.map s) ≫ P.map (U.map a.hom) = P.map (U.map (s ≫ a.hom))
  exact (P.map_comp (U.map s) (U.map a.hom)).symm.trans
    (congrArg P.map (U.map_comp s a.hom).symm)

private theorem moduloSix_eq : moduloSix = pulled (integers ≫ alpha.hom) := first_step integers alpha

example : readBoth moduloSix = (((3 : ZMod 6), 1), (2, 2)) ∧
    readBoth moduloThree = (((0 : ZMod 3), 1), (2, 2)) := by
  have last : moduloThree = pulled ((integers ≫ alpha.hom) ≫ beta.hom) := by
    unfold moduloThree
    rw [moduloSix_eq]
    exact first_step _ beta
  rw [moduloSix_eq, last, read_values, read_values]
  decide

example : readBoth (leftPath alpha (pulled integers) valuesSix) = (((3 : ZMod 6), 1), (2, 2)) ∧
    readBoth (rightPath alpha (pulled integers) valuesSix) = (((3 : ZMod 6), 1), (2, 2)) := by
  rw [left_compute, right_compute, read_values]
  decide

example : readBoth (leftPath composite (pulled integers) valuesThree) = (((0 : ZMod 3), 1), (1, 2)) ∧
    readBoth (rightPath composite (pulled integers) valuesThree) = (((0 : ZMod 3), 1), (1, 2)) := by
  rw [left_compute, right_compute, read_values]
  decide

example : readBoth (leftPath beta moduloSix valuesThree) = (((0 : ZMod 3), 1), (1, 2)) ∧
    readBoth (rightPath beta moduloSix valuesThree) = (((0 : ZMod 3), 1), (1, 2)) := by
  rw [moduloSix_eq, left_compute, right_compute, read_values]
  decide

end ConstantSliceModuleCompositeCoefficientTest
