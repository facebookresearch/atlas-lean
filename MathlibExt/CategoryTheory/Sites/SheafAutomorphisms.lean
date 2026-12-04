/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.Endomorphisms
public import MathlibExt.CategoryTheory.Monoidal.Internal.FunctorCategoryGrp
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# Units of internal monoid sheaves and automorphism sheaves

For any site `J` and value universe `w`, the units of a monoid sheaf form a
sheaf of groups. Taking units of the internal endomorphism monoid gives the
sheaf of invertible generalized endomorphisms. The latter requires only the
chosen closed structure of its one object; callers with `MonoidalClosed`
on their sheaf category can use it directly. No subcanonicity is used.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Sheaf

open Category MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj CategoryTheory.Obj

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

local instance : MonoidalCategory (Sheaf J (Type w)) :=
  (inferInstance : CartesianMonoidalCategory (Sheaf J (Type w))).toMonoidalCategory

local instance : (sheafToPresheaf J (Type w)).Monoidal :=
  ObjectProperty.monoidalι _

/-- For an internal monoid `M` in `Sheaf J (Type w)`, the monoid-valued
presheaf with carrier `M.X.obj`, whose multiplication and unit are the
components of the internal monoid operations. -/
def monoidPoints (M : Mon (Sheaf J (Type w))) : Cᵒᵖ ⥤ MonCat.{w} :=
  (Monoidal.monFunctorCategoryEquivalence Cᵒᵖ (Type w)).functor.obj
    ((sheafToPresheaf J (Type w)).mapMon.obj M) ⋙ MonTypeEquivalenceMon.functor

/-- For an internal monoid `M` in type-valued sheaves on any site `J`, the
presheaf of groups taking each probe to the units of `monoidPoints J M` at
that probe; restriction is the native map of units of a monoid homomorphism. -/
def unitsPresheaf (M : Mon (Sheaf J (Type w))) : Cᵒᵖ ⥤ GrpCat.{w} :=
  monoidPoints J M ⋙ MonCat.units

/-- The underlying type-valued presheaf of units of any internal monoid sheaf
satisfies descent on `J`, with independent site-object, Hom, and value universes. -/
theorem unitsPresheaf_isSheaf (M : Mon (Sheaf J (Type w))) :
    Presheaf.IsSheaf J (unitsPresheaf J M ⋙ forget GrpCat) := by
  apply Presheaf.isSheaf_comp_of_isSheaf J (monoidPoints J M)
    (MonCat.units ⋙ forget GrpCat)
  apply Presheaf.isSheaf_of_isSheaf_comp J (monoidPoints J M) (forget MonCat)
  exact M.X.property

/-- The sheaf of units of an internal monoid sheaf `M`. Its sections at a
probe `U` are `(monoidPoints J M).obj U`'s units, and its restrictions are
maps of units; no subcanonical or closed-category hypothesis is required. -/
def unitsObject (M : Mon (Sheaf J (Type w))) : Sheaf J (Type w) :=
  ⟨unitsPresheaf J M ⋙ forget GrpCat, unitsPresheaf_isSheaf J M⟩

/-- The group object on the sheaf of units of `M`, with pointwise unit,
multiplication, and inversion inherited from the units groups. -/
@[implicit_reducible]
def unitsGroup (M : Mon (Sheaf J (Type w))) : Grp (Sheaf J (Type w)) := by
  let A := unitsObject J M
  letI : GrpObj ((sheafToPresheaf J (Type w)).obj A) :=
    ((Monoidal.grpCatFunctorInternalization Cᵒᵖ).functor.obj
      (unitsPresheaf J M)).grp
  letI : GrpObj A := (fullyFaithfulSheafToPresheaf J (Type w)).grpObj A
  exact ⟨A⟩

/-- Forget the inverse witness of a unit section to its value in the monoid
sheaf `M`: at each probe the component is `Units.val`. -/
def unitsInclusion (M : Mon (Sheaf J (Type w))) : (unitsGroup J M).X ⟶ M.X :=
  ObjectProperty.homMk
    { app U := ↾fun g ↦ g.val
      naturality _ _ _ := by ext; rfl }

/-- The units inclusion of an internal monoid sheaf preserves the unit. -/
@[reassoc (attr := simp)]
theorem unitsInclusion_one (M : Mon (Sheaf J (Type w))) :
    η[(unitsGroup J M).X] ≫ unitsInclusion J M = η[M.X] := by
  apply (sheafToPresheaf J (Type w)).map_injective
  ext U x
  rfl

/-- The units inclusion of an internal monoid sheaf preserves multiplication. -/
@[reassoc (attr := simp)]
theorem unitsInclusion_mul (M : Mon (Sheaf J (Type w))) :
    μ[(unitsGroup J M).X] ≫ unitsInclusion J M =
      (unitsInclusion J M ⊗ₘ unitsInclusion J M) ≫ μ[M.X] := by
  apply (sheafToPresheaf J (Type w)).map_injective
  ext U x
  rfl

/-- The units inclusion is a monomorphism: equality of the values of two
unit sections implies equality of their inverse witnesses as well. -/
instance unitsInclusion_mono (M : Mon (Sheaf J (Type w))) : Mono (unitsInclusion J M) :=
  ⟨fun {W} f g h ↦ by
    apply (sheafToPresheaf J (Type w)).map_injective
    ext U x
    apply Units.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((sheafToPresheaf J (Type w)).congr_map h) U) x⟩

/-- For any site `J` and closed sheaf `X : Sheaf J (Type w)`, the internal
group of invertible generalized endomorphisms, defined as `unitsGroup J (endMon X)`.
Its multiplication is composition with the first factor applied first. -/
@[implicit_reducible]
def automorphismGroup (X : Sheaf J (Type w)) [Closed X] : Grp (Sheaf J (Type w)) :=
  unitsGroup J (MonoidalClosed.endMon X)

/-- The inclusion of invertible generalized endomorphisms into `[X, X]`,
sending each unit to its underlying endomorphism section. -/
def automorphismInclusion (X : Sheaf J (Type w)) [Closed X] :
    (automorphismGroup J X).X ⟶ (ihom X).obj X :=
  unitsInclusion J (MonoidalClosed.endMon X)

/-- For any site and closed sheaf `X`, the automorphism inclusion sends the
internal group identity to `MonoidalClosed.id X`. -/
@[reassoc (attr := simp)]
theorem automorphismInclusion_one (X : Sheaf J (Type w)) [Closed X] :
    η[(automorphismGroup J X).X] ≫ automorphismInclusion J X = MonoidalClosed.id X :=
  unitsInclusion_one J (MonoidalClosed.endMon X)

/-- For any site and closed sheaf `X`, the automorphism inclusion carries
internal group multiplication to `MonoidalClosed.comp X X X`, first factor first. -/
@[reassoc (attr := simp)]
theorem automorphismInclusion_mul (X : Sheaf J (Type w)) [Closed X] :
    μ[(automorphismGroup J X).X] ≫ automorphismInclusion J X =
      (automorphismInclusion J X ⊗ₘ automorphismInclusion J X) ≫
        MonoidalClosed.comp X X X :=
  unitsInclusion_mul J (MonoidalClosed.endMon X)

/-- The inclusion of automorphisms into internal endomorphisms is monic. -/
instance automorphismInclusion_mono (X : Sheaf J (Type w)) [Closed X] :
    Mono (automorphismInclusion J X) := unitsInclusion_mono J (MonoidalClosed.endMon X)

/-- Mathlib equips `Sheaf J (Type w)` both with the monoidal structure of the
monoidal full subcategory `ObjectProperty.fullMonoidalSubcategory` and with its
Cartesian monoidal structure; their tensor functors agree. A chosen closed
structure on `X` for the former, such as one supplied by an ambient
`MonoidalClosed (Sheaf J (Type w))`, is one for the Cartesian structure used
above, with the same internal Hom and adjunction. -/
abbrev closedOfFullMonoidal (X : Sheaf J (Type w))
    [h : @Closed _ _ (ObjectProperty.fullMonoidalSubcategory (Presheaf.IsSheaf J)) X] :
    Closed X where
  rightAdj := @ihom _ _ _ X h
  adj := @ihom.adjunction _ _ _ X h

end CategoryTheory.Sheaf
