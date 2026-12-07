/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.InternalCommRingEquivalence
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic

/-! Adjoining a terminal coordinate gives a Cartesian self-equivalence of `Type`.
The induced commutative ring functors transport the diagonal and second projection of a
product of residue rings, while the carrier unit inserts and the counit removes that coordinate. -/

noncomputable section

open CategoryTheory
open scoped RingObj CommRingObj

namespace InternalCommRingEquivalenceTests

private def appendUnit : Type ⥤ Type where
  obj X := X × PUnit
  map f := ↾fun p ↦ (f p.1, p.2)

private def terminalCoordinate (X : Type) : X ≅ X × PUnit where
  hom := ↾fun x ↦ (x, PUnit.unit)
  inv := ↾Prod.fst
  hom_inv_id := rfl
  inv_hom_id := ConcreteCategory.hom_ext _ _ (fun ⟨_, ⟨⟩⟩ ↦ rfl)

private def carrier : Type ≌ Type where
  functor := appendUnit
  inverse := 𝟭 Type
  unitIso := NatIso.ofComponents terminalCoordinate (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun X ↦ (terminalCoordinate X).symm) (fun _ ↦ rfl)
  functor_unitIso_comp _ := ConcreteCategory.hom_ext _ _ (fun ⟨_, ⟨⟩⟩ ↦ rfl)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 7
private abbrev R : CommRingObjCat Type := CommRingObjCat.mk (A : Type)
private abbrev S : CommRingObjCat Type := CommRingObjCat.mk (A × A : Type)
private abbrev e := carrier.internalCommRingEquivalence

private def ofRingHom {X Y : Type} [CommRing X] [CommRing Y] (f : X →+* Y) :
    CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y where
  hom := ↾f
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_zero f)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_one f)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ map_add f p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ map_mul f p.1 p.2) }

private def diagonal : R ⟶ S := ofRingHom ((RingHom.id A).prod (RingHom.id A))
private def second : S ⟶ R := ofRingHom (RingHom.snd A A)

example : (e.functor.map diagonal).hom ((4 : A), PUnit.unit) = (((4, 4) : A × A), PUnit.unit) :=
  rfl

example : (e.inverse.map second).hom ((3, 5) : A × A) = (5 : A) := rfl

example : (e.unitIso.hom.app S).hom ((2, 6) : A × A) = (((2, 6) : A × A), PUnit.unit) := rfl

example : (e.counitIso.hom.app S).hom (((1, 4) : A × A), PUnit.unit) = ((1, 4) : A × A) := rfl

example : (e.unitIso.inv.app S).hom (((2, 6) : A × A), PUnit.unit) = ((2, 6) : A × A) :=
  congrArg (fun f : S ⟶ S ↦ f.hom ((2, 6) : A × A)) (e.unitIso.hom_inv_id_app S)

example : (e.counitIso.inv.app S).hom ((1, 4) : A × A) = (((1, 4) : A × A), PUnit.unit) :=
  congrArg (fun f : (e.inverse ⋙ e.functor).obj S ⟶ (e.inverse ⋙ e.functor).obj S ↦
    f.hom (((1, 4) : A × A), PUnit.unit)) (e.counitIso.hom_inv_id_app S)

end InternalCommRingEquivalenceTests
