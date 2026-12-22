/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingRepresentable

/-!
# Commutative ring objects in `Type`

The ring-valued function presheaf of an ordinary commutative ring is represented by
its carrier. In the other direction the ring of global elements recovers the internal
ring's carrier by evaluation at the unique point of the tensor unit.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace CategoryTheory

universe u

private abbrev functionRing (R : CommRingCat.{u}) : (Type u)ᵒᵖ ⥤ CommRingCat.{u} :=
  CommRingCat.coyoneda.flip.obj R

private def represented (R : CommRingCat.{u}) :
    (functionRing R ⋙ forget CommRingCat).RepresentableBy (R : Type u) where
  homEquiv :=
    { toFun := fun f ↦ fun x ↦ f x
      invFun := fun f ↦ ↾f
      left_inv := fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv_comp _ _ := rfl

private abbrev internal (R : CommRingCat.{u}) : CommRingObjCat (Type u) :=
  CommRingObj.catOfRepresentableBy (R : Type u) (functionRing R) (represented R)

private def internalize : CommRingCat.{u} ⥤ CommRingObjCat (Type u) where
  obj := internal
  map f :=
    { hom := ↾f.hom
      isRingHom :=
        { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ f.hom.map_zero
          one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ f.hom.map_one
          add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ f.hom.map_add x.1 x.2
          mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ f.hom.map_mul x.1 x.2 } }
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev globalRing : CommRingObjCat (Type u) ⥤ CommRingCat.{u} :=
  yonedaCommRing ⋙ (evaluation (Type u)ᵒᵖ CommRingCat).obj (op (𝟙_ (Type u)))

private def globalIso (R : CommRingCat.{u}) : (internalize ⋙ globalRing).obj R ≅ R := by
  letI : Unique (𝟙_ (Type u)) := by
    change Unique (PUnit : Type u)
    infer_instance
  exact (CommRingObj.yonedaIso (R : Type u) (functionRing R) (represented R)).app
    (op (𝟙_ (Type u))) ≪≫ (CommRingCat.coyonedaUnique (n := 𝟙_ (Type u))).app R

private def evalIso (R : CommRingObjCat (Type u)) : (globalRing ⋙ internalize).obj R ≅ R where
  hom :=
    { hom := ↾fun (x : 𝟙_ (Type u) ⟶ R.X) ↦ x PUnit.unit
      isRingHom :=
        { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
          one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
          add_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
          mul_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl } }
  inv :=
    { hom := ↾fun x ↦ (↾fun _ ↦ x : 𝟙_ (Type u) ⟶ R.X)
      isRingHom :=
        { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
          one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
          add_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
          mul_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl } }
  hom_inv_id := by
    apply CommRingObjCat.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    let z : 𝟙_ (Type u) ⟶ R.X := x
    change (↾fun _ ↦ z PUnit.unit) = z
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  inv_hom_id := rfl

/-- Ordinary commutative rings are equivalent to commutative ring objects in `Type`.
The forward functor keeps the original carrier and ring hom. The inverse takes global
points, with the counit given by evaluation at the unique point of the tensor unit. -/
def commRingCatEquivCommRingObjType : CommRingCat.{u} ≌ CommRingObjCat (Type u) where
  functor := internalize
  inverse := globalRing
  unitIso := (NatIso.ofComponents globalIso (by
    intro R S f
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ ↦ rfl)).symm
  counitIso := NatIso.ofComponents evalIso (by
    intro R S f
    apply CommRingObjCat.hom_ext
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Internalization commutes with forgetting to the carrier in `Type`. The comparison
is the identity on the underlying type; on arrows it identifies the original functions. -/
def commRingCatEquivCommRingObjTypeForget :
    commRingCatEquivCommRingObjType.functor ⋙ CommRingObjCat.forget (Type u) ≅
      forget CommRingCat.{u} := by
  change internalize ⋙ CommRingObjCat.forget (Type u) ≅ forget CommRingCat.{u}
  refine NatIso.ofComponents (fun R ↦ ?_) ?_
  · change (R : Type u) ≅ (R : Type u)
    exact Iso.refl _
  · intro R S f
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end CategoryTheory
