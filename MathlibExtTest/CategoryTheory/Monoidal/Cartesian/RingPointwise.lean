/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise

/-!
Consumer checks for pointwise rings in functor categories: the pointwise operations, the order of
multiplication, component recovery of rings, restriction maps and ring arrows, and commutative
rings.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj RingObj

universe w v u

namespace RingPointwiseTest

variable {C : Type u} [Category.{v} C]

example (F : C ⥤ RingCat.{w}) (X : C) (x y : F.obj X) :
    letI := RingObj.ofFunctor F
    μ[F ⋙ forget RingCat].app X (x, y) = x * y ∧ σ[F ⋙ forget RingCat].app X (x, y) = x + y :=
  ⟨rfl, rfl⟩

/-- Recovering the component ring of the pointwise ring gives the original multiplication, in
the original order. -/
example (F : C ⥤ RingCat.{w}) (X : C) (x y : F.obj X) :
    letI := RingObj.ofFunctor F
    letI := RingObj.componentRing (F ⋙ forget RingCat) X
    (x * y : (F ⋙ forget RingCat).obj X) = (x * y : F.obj X) := rfl

example (S : C ⥤ Type w) [RingObj S] {X Y : C} (f : X ⟶ Y) (x : S.obj X) :
    (RingObj.componentFunctor S).map f x = S.map f x := rfl

example (S : C ⥤ Type w) [RingObj S] (X : C) (x y : S.obj X) :
    letI := RingObj.componentRing S X
    x * y = μ[S].app X (x, y) := rfl

example (S : C ⥤ Type w) [RingObj S] (X : C) :
    (RingObj.componentCarrierIso S).hom.app X = 𝟙 _ ∧
      (RingObj.componentCarrierIso S).inv.app X = 𝟙 _ := ⟨rfl, rfl⟩

example {R S : RingObjCat (C ⥤ Type w)} (f : R ⟶ S) (X : C) (x : R.X.obj X) :
    (RingObj.componentCatFunctor.map f).app X x = f.hom.app X x := rfl

example (F : C ⥤ RingCat.{w}) : (RingObjCat.ofFunctor F).X = F ⋙ forget RingCat := rfl

example (F : C ⥤ CommRingCat.{w}) (X : C) (x y : F.obj X) :
    letI := CommRingObj.ofFunctor F
    μ[F ⋙ forget CommRingCat].app X (x, y) = y * x := mul_comm x y

example {R S : RingObjCat (C ⥤ Type w)} (f : R ⟶ S) :
    RingObj.componentCatFunctor.map f = RingObj.componentHom f := rfl

example (S : C ⥤ Type w) [CommRingObj S] (X : C) (x y : S.obj X) :
    letI := CommRingObj.componentCommRing S X
    x * y = μ[S].app X (x, y) ∧ x * y = y * x := by
  let := CommRingObj.componentCommRing S X
  exact ⟨rfl, mul_comm x y⟩

example (S : C ⥤ Type w) [CommRingObj S] {X Y : C} (f : X ⟶ Y) (x : S.obj X) :
    (CommRingObj.componentFunctor S).map f x = S.map f x := rfl

example {R S : CommRingObjCat (C ⥤ Type w)} (f : R ⟶ S) (X : C) (x : R.X.obj X) :
    (CommRingObj.componentCatFunctor.map f).app X x = f.hom.app X x := rfl

end RingPointwiseTest
