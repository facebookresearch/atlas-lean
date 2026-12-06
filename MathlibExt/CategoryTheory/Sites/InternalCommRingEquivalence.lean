/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.Category.Ring.Limits

/-!
# Internal commutative rings in sheaves of types

On any site, internal commutative rings in sheaves of types are equivalent to
commutative-ring-valued sheaves. The two functors use the same section types,
restrictions and morphism functions. The five ring operations are read or assembled
pointwise, and the unit and counit are identities on sections in both directions.
The site and section universes are independent; no sheafification is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj

universe v u w

namespace CategoryTheory.InternalSheafAlgebra

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The monoidal structure on `Sheaf J (Type w)` underlying its chosen Cartesian monoidal
structure. -/
scoped instance (priority := high) monoidal : MonoidalCategory (Sheaf J (Type w)) :=
  (inferInstance : CartesianMonoidalCategory (Sheaf J (Type w))).toMonoidalCategory

/-- The braiding of the chosen Cartesian structure on sheaves of types. -/
scoped instance braided : BraidedCategory (Sheaf J (Type w)) :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- The inclusion into presheaves of types is strong monoidal, with identity comparison maps. -/
scoped instance inclusionMonoidal : (sheafToPresheaf J (Type w)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _ }

end CategoryTheory.InternalSheafAlgebra

open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.CommRingObj

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

private local instance : ReflectsLimitsOfSize.{v, max v u} (forget CommRingCat.{w}) where
  reflectsLimitsOfShape :=
    { reflectsLimit {F} :=
        { reflects {c} h := by
            have : HasLimit (F ⋙ forget CommRingCat.{w}) := ⟨⟨_, h⟩⟩
            have : Small.{w} (F ⋙ forget CommRingCat.{w}).sections :=
              (Types.hasLimit_iff_small_sections _).mp inferInstance
            let := reflectsLimit_of_reflectsIsomorphisms F (forget CommRingCat.{w})
            exact ⟨isLimitOfReflects (forget CommRingCat.{w}) h⟩ } }

/-- Forget the operations of a commutative-ring-valued sheaf, retaining its section types and
restriction functions as a sheaf of types. -/
abbrev sheafCarrier (R : Sheaf J CommRingCat.{w}) : Sheaf J (Type w) :=
  (sheafCompose J (forget CommRingCat.{w})).obj R

/-- The internal commutative ring on `sheafCarrier J R` evaluates to the zero, addition,
negation, unit and multiplication of `R.obj.obj U` on each `U`. -/
@[reducible]
def ofSheaf (R : Sheaf J CommRingCat.{w}) : CommRingObj (sheafCarrier J R) := by
  let P := R.obj ⋙ forget CommRingCat
  letI : CommRingObj P := ofFunctor R.obj
  letI : AddMonObj (sheafCarrier J R) :=
    { zero := ⟨AddMonObj.zero (X := P)⟩
      add := ⟨AddMonObj.add (X := P)⟩
      zero_add := ObjectProperty.hom_ext _ (AddMonObj.zero_add P)
      add_zero := ObjectProperty.hom_ext _ (AddMonObj.add_zero P)
      add_assoc := ObjectProperty.hom_ext _ (AddMonObj.add_assoc P) }
  letI : AddGrpObj (sheafCarrier J R) :=
    { toAddMonObj := inferInstance
      neg := ⟨AddGrpObj.neg (X := P)⟩
      left_neg := ObjectProperty.hom_ext _ (AddGrpObj.left_neg P)
      right_neg := ObjectProperty.hom_ext _ (AddGrpObj.right_neg P) }
  letI : MonObj (sheafCarrier J R) :=
    { one := ⟨MonObj.one (X := P)⟩
      mul := ⟨MonObj.mul (X := P)⟩
      one_mul := ObjectProperty.hom_ext _ (MonObj.one_mul P)
      mul_one := ObjectProperty.hom_ext _ (MonObj.mul_one P)
      mul_assoc := ObjectProperty.hom_ext _ (MonObj.mul_assoc P) }
  exact
    { toAddGrpObj := inferInstance
      toMonObj := inferInstance
      toIsCommAddMonObj := ⟨by
        apply ObjectProperty.hom_ext
        ext U x
        exact add_comm (G := R.obj.obj U) x.2 x.1⟩
      toIsCommMonObj := ⟨by
        apply ObjectProperty.hom_ext
        ext U x
        exact mul_comm (G := R.obj.obj U) x.2 x.1⟩
      mul_add := ObjectProperty.hom_ext _ (RingObj.mul_add P)
      add_mul := ObjectProperty.hom_ext _ (RingObj.add_mul P) }

/-- Assemble a commutative-ring-valued sheaf into an internal commutative ring using `ofSheaf`.
The image of a sheaf morphism has the original component functions. -/
def ringSheafToInternal (J : GrothendieckTopology C) :
    Sheaf J CommRingCat.{w} ⥤ CommRingObjCat (Sheaf J (Type w)) where
  obj R := { X := sheafCarrier J R, commRingObj := ofSheaf J R }
  map {R S} f := by
    letI : CommRingObj (sheafCarrier J R) := ofSheaf J R
    letI : CommRingObj (sheafCarrier J S) := ofSheaf J S
    let g := (sheafCompose J (forget CommRingCat.{w})).map f
    let hg : IsRingHom g :=
      { toIsAddMonHom :=
          { zero_hom := by apply ObjectProperty.hom_ext; ext U x; exact (f.hom.app U).hom.map_zero
            add_hom := by
              apply ObjectProperty.hom_ext
              ext U x
              exact (f.hom.app U).hom.map_add x.1 x.2 }
        toIsMonHom :=
          { one_hom := by apply ObjectProperty.hom_ext; ext U x; exact (f.hom.app U).hom.map_one
            mul_hom := by
              apply ObjectProperty.hom_ext
              ext U x
              exact (f.hom.app U).hom.map_mul x.1 x.2 } }
    exact { hom := g, isRingHom := hg }
  map_id R := CommRingObjCat.hom_ext ((sheafCompose J (forget CommRingCat.{w})).map_id R)
  map_comp f g := CommRingObjCat.hom_ext ((sheafCompose J (forget CommRingCat.{w})).map_comp f g)

/-- Evaluate an internal commutative ring in sheaves of types to a commutative-ring-valued
sheaf. Its sections, restrictions and morphism functions are those of the internal carrier,
and its ring operations are evaluations of the internal arrows. -/
def internalToRingSheaf (J : GrothendieckTopology C) :
    CommRingObjCat (Sheaf J (Type w)) ⥤ Sheaf J CommRingCat.{w} :=
  ObjectProperty.lift _ ((sheafToPresheaf J (Type w)).mapCommRingObj ⋙ componentCatFunctor)
    fun R ↦ by
      apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget CommRingCat.{w})
      refine (Presheaf.isSheaf_of_iso_iff (J := J) ?_).mpr R.X.property
      exact NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- For an internal commutative sheaf ring, evaluation followed by assembly is isomorphic to
the original ring via an isomorphism from the original whose section functions are identities. -/
def internalRingSheafUnit (R : CommRingObjCat (Sheaf J (Type w))) :
    R ≅ (internalToRingSheaf J ⋙ ringSheafToInternal J).obj R := by
  let carrierIso : R.X ≅ ((internalToRingSheaf J ⋙ ringSheafToInternal J).obj R).X :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl))
  exact
    { hom :=
        { hom := carrierIso.hom
          isRingHom :=
            { toIsAddMonHom :=
                { zero_hom := by apply ObjectProperty.hom_ext; ext U x; rfl
                  add_hom := by apply ObjectProperty.hom_ext; ext U x; rfl }
              toIsMonHom :=
                { one_hom := by apply ObjectProperty.hom_ext; ext U x; rfl
                  mul_hom := by apply ObjectProperty.hom_ext; ext U x; rfl } } }
      inv :=
        { hom := carrierIso.inv
          isRingHom :=
            { toIsAddMonHom :=
                { zero_hom := by apply ObjectProperty.hom_ext; ext U x; rfl
                  add_hom := by apply ObjectProperty.hom_ext; ext U x; rfl }
              toIsMonHom :=
                { one_hom := by apply ObjectProperty.hom_ext; ext U x; rfl
                  mul_hom := by apply ObjectProperty.hom_ext; ext U x; rfl } } }
      hom_inv_id := CommRingObjCat.hom_ext carrierIso.hom_inv_id
      inv_hom_id := CommRingObjCat.hom_ext carrierIso.inv_hom_id }

/-- For a commutative-ring-valued sheaf, assembly followed by evaluation is isomorphic to
the original sheaf via an isomorphism to the original whose section functions are identities. -/
def internalRingSheafCounit (R : Sheaf J CommRingCat.{w}) :
    (ringSheafToInternal J ⋙ internalToRingSheaf J).obj R ≅ R :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦
      { hom := ConcreteCategory.ofHom (C := CommRingCat)
          { toFun := fun x ↦ x
            map_zero' := rfl
            map_one' := rfl
            map_add' _ _ := rfl
            map_mul' _ _ := rfl }
        inv := ConcreteCategory.ofHom (C := CommRingCat)
          { toFun := fun x ↦ x
            map_zero' := rfl
            map_one' := rfl
            map_add' _ _ := rfl
            map_mul' _ _ := rfl }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (by intros; ext x; rfl))

/-- On a site `(C, J)`, internal commutative rings in sheaves of types and sheaves valued in
`CommRingCat` are equivalent via `internalToRingSheaf J` and `ringSheafToInternal J`.
Both directions of the unit and counit have identity functions on sections. -/
def internalRingSheafEquivalence (J : GrothendieckTopology C) :
    CommRingObjCat (Sheaf J (Type w)) ≌ Sheaf J CommRingCat.{w} where
  functor := internalToRingSheaf J
  inverse := ringSheafToInternal J
  unitIso := NatIso.ofComponents (internalRingSheafUnit J)
    (fun _ ↦ CommRingObjCat.hom_ext (by apply ObjectProperty.hom_ext; ext U x; rfl))
  counitIso := NatIso.ofComponents (internalRingSheafCounit J)
    (fun _ ↦ by apply ObjectProperty.hom_ext; ext U x; rfl)
  functor_unitIso_comp _ := by apply ObjectProperty.hom_ext; ext U x; rfl

end CategoryTheory.CommRingObj
