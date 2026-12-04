/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Pointwise rings in functor categories

A ring-valued functor gives its underlying type-valued functor the native pointwise ring-object
structure. Conversely, an internal ring in a type-valued functor category supplies ordinary rings
on its original component types and ring homomorphisms on its original restriction functions.
All operations are evaluations of the internal arrows. For commutative rings the same carriers
and maps give commutative-ring-valued functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj

namespace CategoryTheory

universe v u w

variable {C : Type u} [Category.{v} C]

namespace RingObj

/-- A functor `F : C ⥤ RingCat` equips `F ⋙ forget RingCat` with the native internal ring
whose zero, addition, negation, unit and multiplication are pointwise those of `F.obj X`.
Naturality is given by the original ring homomorphisms. Both distributivity laws are retained. -/
@[reducible]
def ofFunctor (F : C ⥤ RingCat.{w}) : RingObj (F ⋙ forget RingCat) where
  zero :=
    { app X := TypeCat.ofHom (fun _ ↦ (0 : F.obj X))
      naturality _ _ f := by ext x; exact (F.map f).hom.map_zero.symm }
  add :=
    { app X := TypeCat.ofHom (fun x : F.obj X × F.obj X ↦ x.1 + x.2)
      naturality _ _ f := by ext x; exact ((F.map f).hom.map_add x.1 x.2).symm }
  zero_add := by ext X x; exact zero_add (M := F.obj X) x.2
  add_zero := by ext X x; exact add_zero (M := F.obj X) x.1
  add_assoc := by ext X x; exact add_assoc (G := F.obj X) x.1.1 x.1.2 x.2
  add_comm := by ext X x; exact add_comm (G := F.obj X) x.2 x.1
  neg :=
    { app X := TypeCat.ofHom (fun x : F.obj X ↦ -x)
      naturality _ _ f := by ext x; exact ((F.map f).hom.map_neg x).symm }
  left_neg := by ext X x; exact neg_add_cancel (G := F.obj X) x
  right_neg := by ext X x; exact add_neg_cancel (G := F.obj X) x
  one :=
    { app X := TypeCat.ofHom (fun _ ↦ (1 : F.obj X))
      naturality _ _ f := by ext x; exact (F.map f).hom.map_one.symm }
  mul :=
    { app X := TypeCat.ofHom (fun x : F.obj X × F.obj X ↦ x.1 * x.2)
      naturality _ _ f := by ext x; exact ((F.map f).hom.map_mul x.1 x.2).symm }
  one_mul := by ext X x; exact one_mul (M := F.obj X) x.2
  mul_one := by ext X x; exact mul_one (M := F.obj X) x.1
  mul_assoc := by ext X x; exact mul_assoc (G := F.obj X) x.1.1 x.1.2 x.2
  mul_add := by ext X x; exact _root_.mul_add (R := F.obj X) x.1 x.2.1 x.2.2
  add_mul := by ext X x; exact _root_.add_mul (R := F.obj X) x.1.1 x.1.2 x.2

variable (S : C ⥤ Type w) [RingObj S]

/-- For an internal ring `S` in `C ⥤ Type w`, its original component type at `X` has ring
operations obtained by evaluating the internal zero, addition, negation, unit and multiplication
arrows. The internal ring diagrams supply the ordinary ring laws. -/
@[reducible]
def componentRing (X : C) : Ring (S.obj X) := by
  letI : Zero (S.obj X) := ⟨(AddMonObj.zero (X := S)).app X PUnit.unit⟩
  letI : Add (S.obj X) := ⟨fun x y ↦ (AddMonObj.add (X := S)).app X (x, y)⟩
  letI : Neg (S.obj X) := ⟨fun x ↦ (AddGrpObj.neg (X := S)).app X x⟩
  letI : One (S.obj X) := ⟨(MonObj.one (X := S)).app X PUnit.unit⟩
  letI : Mul (S.obj X) := ⟨fun x y ↦ (MonObj.mul (X := S)).app X (x, y)⟩
  exact Ring.ofMinimalAxioms
    (fun x y z ↦ congrArg (fun f ↦ f.app X ((x, y), z)) (AddMonObj.add_assoc S))
    (fun x ↦ congrArg (fun f ↦ f.app X (PUnit.unit, x)) (AddMonObj.zero_add S))
    (fun x ↦ congrArg (fun f ↦ f.app X x) (AddGrpObj.left_neg S))
    (fun x y z ↦ congrArg (fun f ↦ f.app X ((x, y), z)) (MonObj.mul_assoc S))
    (fun x ↦ congrArg (fun f ↦ f.app X (PUnit.unit, x)) (MonObj.one_mul S))
    (fun x ↦ congrArg (fun f ↦ f.app X (x, PUnit.unit)) (MonObj.mul_one S))
    (fun x y z ↦ congrArg (fun f ↦ f.app X (x, (y, z))) (RingObj.mul_add S))
    (fun x y z ↦ congrArg (fun f ↦ f.app X ((x, y), z)) (RingObj.add_mul S))

attribute [local instance] componentRing

/-- For an internal ring `S : C ⥤ Type w`, the ring-valued functor has original carrier
`S.obj X` at `X` and original restriction function `S.map f` at `f`. Its operations are the
evaluated internal operations; identities and composition are the original functor laws. -/
@[simps! obj_carrier map_hom_apply]
def componentFunctor : C ⥤ RingCat.{w} where
  obj X := RingCat.of (S.obj X)
  map f := RingCat.ofHom
    { toFun := S.map f
      map_zero' := by
        exact (congrArg (fun h ↦ h PUnit.unit) ((AddMonObj.zero (X := S)).naturality f)).symm
      map_one' := by
        exact (congrArg (fun h ↦ h PUnit.unit) ((MonObj.one (X := S)).naturality f)).symm
      map_add' x y :=
        (congrArg (fun h ↦ h (x, y)) ((AddMonObj.add (X := S)).naturality f)).symm
      map_mul' x y :=
        (congrArg (fun h ↦ h (x, y)) ((MonObj.mul (X := S)).naturality f)).symm }
  map_id X := RingCat.hom_ext (RingHom.ext (fun x ↦ congrArg (fun f ↦ f x) (S.map_id X)))
  map_comp f g := RingCat.hom_ext (RingHom.ext (fun x ↦ congrArg (fun h ↦ h x) (S.map_comp f g)))

/-- For an internal ring `S` in a type-valued functor category, the recovered ring-valued functor
forgets to `S` through identity functions in both directions, commuting with its restrictions. -/
def componentCarrierIso : componentFunctor S ⋙ forget RingCat ≅ S :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- An internal ring morphism `f : R ⟶ S` in a type-valued functor category induces ring maps
with original component functions `f.hom.app X`. Their naturality is the original naturality of
`f.hom`; both component ring structures are evaluations of the internal structures. -/
@[simps! app_hom_apply]
def componentHom {R S : RingObjCat (C ⥤ Type w)} (f : R ⟶ S) :
    componentFunctor R.X ⟶ componentFunctor S.X where
  app X := RingCat.ofHom
    { toFun := f.hom.app X
      map_zero' := congrArg (fun h ↦ h.app X PUnit.unit) (IsAddMonHom.zero_hom f.hom)
      map_one' := congrArg (fun h ↦ h.app X PUnit.unit) (IsMonHom.one_hom f.hom)
      map_add' x y := congrArg (fun h ↦ h.app X (x, y)) (IsAddMonHom.add_hom f.hom)
      map_mul' x y := congrArg (fun h ↦ h.app X (x, y)) (IsMonHom.mul_hom f.hom) }
  naturality _ _ g := RingCat.hom_ext (RingHom.ext
    (fun x ↦ congrArg (fun h ↦ h x) (f.hom.naturality g)))

end RingObj

/-- Component recovery for internal rings in a type-valued functor category sends each ring to
its original component rings and each internal ring arrow to its component functions.
Identities and compositions are retained componentwise. -/
@[simps! obj map]
def RingObj.componentCatFunctor : RingObjCat (C ⥤ Type w) ⥤ (C ⥤ RingCat.{w}) where
  obj R := RingObj.componentFunctor R.X
  map f := RingObj.componentHom f
  map_id R := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- The bundled internal ring of a ring-valued functor `F : C ⥤ RingCat`: its carrier is
`F ⋙ forget RingCat`, with the pointwise operations of `RingObj.ofFunctor F`. -/
abbrev RingObjCat.ofFunctor (F : C ⥤ RingCat.{w}) : RingObjCat (C ⥤ Type w) :=
  { X := F ⋙ CategoryTheory.forget RingCat, ringObj := RingObj.ofFunctor F }

namespace CommRingObj

/-- A commutative ring-valued functor gives its underlying functor the pointwise native ring
structure and pointwise commutative multiplication, with unchanged carriers and restrictions. -/
@[reducible]
def ofFunctor (F : C ⥤ CommRingCat.{w}) : CommRingObj (F ⋙ forget CommRingCat) :=
  letI : RingObj (F ⋙ forget CommRingCat) :=
    RingObj.ofFunctor (F ⋙ forget₂ CommRingCat RingCat)
  { toIsCommMonObj := { mul_comm := by ext X x; exact mul_comm (G := F.obj X) x.2 x.1 } }

variable (S : C ⥤ Type w) [CommRingObj S]

/-- For an internal commutative ring `S` in `C ⥤ Type w`, the component ring
`RingObj.componentRing S X` on the original type `S.obj X` is commutative, by evaluating the
internal commutativity diagram at `X`. -/
@[reducible]
def componentCommRing (X : C) : CommRing (S.obj X) :=
  letI := RingObj.componentRing S X
  { mul_comm := fun x y ↦ congrArg (fun f ↦ f.app X (y, x)) (IsCommMonObj.mul_comm S) }

attribute [local instance] componentCommRing

/-- For an internal commutative ring `S : C ⥤ Type w`, the commutative-ring-valued functor has
original carrier `S.obj X` and restriction function `S.map f`; its ring maps are those of
`RingObj.componentFunctor S`, with evaluated internal operations. -/
@[simps! obj_carrier map_hom_apply]
def componentFunctor : C ⥤ CommRingCat.{w} where
  obj X := CommRingCat.of (S.obj X)
  map f := CommRingCat.ofHom ((RingObj.componentFunctor S).map f).hom
  map_id X := CommRingCat.hom_ext (RingHom.ext (fun x ↦ congrArg (fun f ↦ f x) (S.map_id X)))
  map_comp f g := CommRingCat.hom_ext (RingHom.ext (fun x ↦
    congrArg (fun h ↦ h x) (S.map_comp f g)))

/-- Component recovery for internal commutative rings in a type-valued functor category sends an
internal ring arrow `f` to the ring maps with original component functions `f.hom.app X`, as for
`RingObj.componentHom`; identities and compositions are retained componentwise. -/
@[simps! obj map_app_hom_apply]
def componentCatFunctor : CommRingObjCat (C ⥤ Type w) ⥤ (C ⥤ CommRingCat.{w}) where
  obj R := componentFunctor R.X
  map f :=
    { app X := CommRingCat.ofHom
        ((RingObj.componentHom ((CommRingObjCat.forget₂RingObjCat _).map f)).app X).hom
      naturality _ _ g := CommRingCat.hom_ext (RingHom.ext
        (fun x ↦ congrArg (fun h ↦ h x) (f.hom.naturality g))) }
  map_id R := by ext X x; rfl
  map_comp f g := by ext X x; rfl

end CommRingObj

end CategoryTheory
