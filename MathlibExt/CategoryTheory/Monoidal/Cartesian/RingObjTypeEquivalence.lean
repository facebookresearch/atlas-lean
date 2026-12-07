/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Pi
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingRepresentable
public import MathlibExt.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Rings as internal ring objects in types

The pointwise ring of functions into an ordinary ring is represented by its underlying type.
Conversely, evaluate the ring of global elements at the unique point of the tensor unit.
Multiplication need not be commutative.
-/

public noncomputable section

universe u

namespace CategoryTheory

open MonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj

set_option backward.isDefEq.respectTransparency false

private abbrev ringPoints (R : RingCat.{u}) : (Type u)ᵒᵖ ⥤ RingCat.{u} where
  obj T := RingCat.of (T.unop → R)
  map f := RingCat.ofHom {
    toFun := fun a t ↦ a (f.unop t)
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

private abbrev ringPointsRepr (R : RingCat.{u}) :
    (ringPoints R ⋙ forget RingCat).RepresentableBy (R : Type u) where
  homEquiv := {
    toFun := fun f t ↦ f t
    invFun := fun f ↦ ↾f
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  homEquiv_comp _ _ := rfl

private def internalRing (R : RingCat.{u}) : RingObjCat (Type u) where
  X := (R : Type u)
  ringObj := RingObj.ofRepresentableBy (R : Type u) (ringPoints R) (ringPointsRepr R)

private abbrev pointsEquiv (R : RingCat.{u}) (T : Type u) :
    (T ⟶ (internalRing R).X) ≃+* (T → R) :=
  RingObj.homRingEquiv (R : Type u) (ringPoints R) (ringPointsRepr R) T

private theorem internal_one (R : RingCat.{u}) (T : Type u) (t : T) :
    (1 : T ⟶ (internalRing R).X) t = (1 : R) :=
  congrArg (fun a : T → R ↦ a t) (map_one (pointsEquiv R T))

private abbrev ordinaryValue (R : RingCat.{u}) {T : Type u}
    (a : T ⟶ (internalRing R).X) (t : T) : R := a t

private theorem internal_mul (R : RingCat.{u}) {T : Type u}
    (a b : T ⟶ (internalRing R).X) (t : T) :
    (a * b) t = ordinaryValue R a t * ordinaryValue R b t :=
  congrArg (fun f : T → R ↦ f t) (map_mul (pointsEquiv R T) a b)

private theorem internal_add (R : RingCat.{u}) {T : Type u}
    (a b : T ⟶ (internalRing R).X) (t : T) :
    (a + b) t = ordinaryValue R a t + ordinaryValue R b t :=
  congrArg (fun f : T → R ↦ f t) (map_add (pointsEquiv R T) a b)

private abbrev internalizeRing : RingCat.{u} ⥤ RingObjCat (Type u) where
  obj := internalRing
  map {R S} f := by
    let h : (internalRing R).X ⟶ (internalRing S).X := ↾f.hom
    refine { hom := h, isRingHom := IsRingHom.ofPointLaws h ?_ ?_ ?_ }
    · intro T
      apply ConcreteCategory.ext_apply
      intro t
      change f.hom ((1 : T ⟶ (internalRing R).X) t) = (1 : T ⟶ (internalRing S).X) t
      rw [internal_one, internal_one, map_one]
    · intro T a b
      apply ConcreteCategory.ext_apply
      intro t
      change f.hom ((a * b) t) = ((a ≫ h) * (b ≫ h)) t
      rw [internal_mul, internal_mul, map_mul]
      rfl
    · intro T a b
      apply ConcreteCategory.ext_apply
      intro t
      change f.hom ((a + b) t) = ((a ≫ h) + (b ≫ h)) t
      rw [internal_add, internal_add, map_add]
      rfl
  map_id _ := RingObjCat.hom_ext rfl
  map_comp _ _ := RingObjCat.hom_ext rfl

private abbrev globalRings : RingObjCat (Type u) ⥤ RingCat.{u} where
  obj R := RingCat.of (𝟙_ (Type u) ⟶ R.X)
  map f := (yonedaRing.map f).app (op (𝟙_ (Type u)))
  map_id _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

private def evalOrdinary (R : RingCat.{u}) : (PUnit.{u + 1} → R) ≃+* R where
  toFun f := f PUnit.unit
  invFun a := fun _ ↦ a
  left_inv := fun f ↦ funext (fun p ↦ by cases p; rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def ringUnit : 𝟭 RingCat.{u} ≅ internalizeRing ⋙ globalRings :=
  NatIso.ofComponents (fun R ↦
    (evalOrdinary R).symm.toRingCatIso ≪≫
      ((RingObj.yonedaIso (R : Type u) (ringPoints R) (ringPointsRepr R)).app
        (op (𝟙_ (Type u)))).symm) (fun _ ↦ RingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

private abbrev evaluateGlobal (R : RingObjCat (Type u)) :
    (internalizeRing.obj (globalRings.obj R)).X ⟶ R.X :=
  ↾fun f ↦ (show 𝟙_ (Type u) ⟶ R.X from f) PUnit.unit

private abbrev constantGlobal (R : RingObjCat (Type u)) :
    R.X ⟶ (internalizeRing.obj (globalRings.obj R)).X :=
  ↾fun a ↦ ↾fun _ ↦ a

private theorem evaluateGlobal_isRingHom (R : RingObjCat (Type u)) :
    IsRingHom (evaluateGlobal R) :=
  IsRingHom.ofPointLaws _
    (fun T ↦ ConcreteCategory.ext_apply fun t ↦ by
      change evaluateGlobal R ((1 : T ⟶ (internalRing (globalRings.obj R)).X) t) =
        (1 : T ⟶ R.X) t
      rw [internal_one]
      rfl)
    (fun a b ↦ ConcreteCategory.ext_apply fun t ↦ by
      change evaluateGlobal R ((a * b) t) = _
      rw [internal_mul]
      rfl)
    (fun a b ↦ ConcreteCategory.ext_apply fun t ↦ by
      change evaluateGlobal R ((a + b) t) = _
      rw [internal_add]
      rfl)

private theorem constantGlobal_isRingHom (R : RingObjCat (Type u)) :
    IsRingHom (constantGlobal R) :=
  IsRingHom.ofPointLaws _
    (fun T ↦ ConcreteCategory.ext_apply fun t ↦ by
      change (constantGlobal R) ((1 : T ⟶ R.X) t) =
        (1 : T ⟶ (internalRing (globalRings.obj R)).X) t
      rw [internal_one]
      rfl)
    (fun a b ↦ ConcreteCategory.ext_apply fun t ↦ by
      change (constantGlobal R) ((a * b) t) =
        ((a ≫ constantGlobal R) * (b ≫ constantGlobal R)) t
      rw [internal_mul]
      rfl)
    (fun a b ↦ ConcreteCategory.ext_apply fun t ↦ by
      change (constantGlobal R) ((a + b) t) =
        ((a ≫ constantGlobal R) + (b ≫ constantGlobal R)) t
      rw [internal_add]
      rfl)

private def ringCounitComponent (R : RingObjCat (Type u)) :
    internalizeRing.obj (globalRings.obj R) ≅ R where
  hom := { hom := evaluateGlobal R, isRingHom := evaluateGlobal_isRingHom R }
  inv := { hom := constantGlobal R, isRingHom := constantGlobal_isRingHom R }
  hom_inv_id := by
    apply RingObjCat.hom_ext
    apply ConcreteCategory.ext_apply
    intro f
    change (↾fun _ : 𝟙_ (Type u) ↦ (show 𝟙_ (Type u) ⟶ R.X from f) PUnit.unit) =
      (show 𝟙_ (Type u) ⟶ R.X from f)
    apply ConcreteCategory.ext_apply
    intro p
    cases p
    rfl
  inv_hom_id := RingObjCat.hom_ext rfl

private def ringCounit : globalRings ⋙ internalizeRing ≅ 𝟭 (RingObjCat (Type u)) :=
  NatIso.ofComponents ringCounitComponent (fun _ ↦ RingObjCat.hom_ext rfl)

/-- Ordinary rings are equivalent to internal ring objects in `Type`. The forward functor
uses the representing carrier and the given ring homomorphisms; the reverse evaluates the
ring-valued Yoneda functor at the tensor unit. -/
def ringCatEquivRingObjType : RingCat.{u} ≌ RingObjCat (Type u) where
  functor := internalizeRing
  inverse := globalRings
  unitIso := ringUnit
  counitIso := ringCounit
  functor_unitIso_comp _ := RingObjCat.hom_ext rfl

/-- Forgetting the internal ring structure after the comparison recovers the original type
and the original functions, by the identity on carriers. -/
def ringCatEquivRingObjTypeForget :
    ringCatEquivRingObjType.functor ⋙ RingObjCat.forget (Type u) ≅ forget RingCat.{u} :=
  NatIso.ofComponents (fun R ↦ Iso.refl (R : Type u)) (fun _ ↦ rfl)

end CategoryTheory
