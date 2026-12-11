/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.Endomorphisms
public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomCoordinates
public import MathlibExt.CategoryTheory.Monoidal.Internal.FunctorCategoryGrp
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Units of internal monoid sheaves and automorphism sheaves

For any site `J` and value universe `w`, the units of a monoid sheaf form a
sheaf of groups. Taking units of the internal endomorphism monoid gives the
sheaf of invertible generalized endomorphisms. The latter requires only the
chosen closed structure of its one object; callers with `MonoidalClosed`
on their sheaf category can use it directly. No subcanonicity is used except
in the explicit Yoneda-coordinate section.

The monoidal structure is the full-subcategory structure
`ObjectProperty.fullMonoidalSubcategory` used by Mathlib's `Sites/CartesianClosed`.
`cartesianMonoidal` retains Mathlib's chosen terminal object, products, and
projections and gives this same monoidal superclass to the Cartesian structure
needed by native group objects. No alternative internal Hom is selected.
Consumers should enable `attribute [local instance] Sheaf.cartesianMonoidal`
when using the group operations and Cartesian-coordinate lemmas below.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Sheaf

open Category MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj CategoryTheory.Obj

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- On `Sheaf J (Type w)`, retain the native chosen terminal object, products,
and projections, with monoidal superclass `ObjectProperty.fullMonoidalSubcategory`,
the structure used by the chosen closed internal Homs. -/
abbrev cartesianMonoidal : CartesianMonoidalCategory (Sheaf J (Type w)) :=
  { (inferInstance : CartesianMonoidalCategory (Sheaf J (Type w))) with
    toMonoidalCategory := ObjectProperty.fullMonoidalSubcategory (Presheaf.IsSheaf J) }

attribute [local instance] cartesianMonoidal

/-- The sheaf inclusion uses its native strict monoidal structure, with identity comparisons. -/
local instance : (sheafToPresheaf J (Type w)).Monoidal :=
  ObjectProperty.monoidalι _

/-- For an internal monoid `M` in `Sheaf J (Type w)`, the monoid-valued
presheaf with carrier `M.X.obj`, whose multiplication and unit are the
components of the internal monoid operations. -/
@[implicit_reducible]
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
@[reassoc]
theorem unitsInclusion_one (M : Mon (Sheaf J (Type w))) :
    η[(unitsGroup J M).X] ≫ unitsInclusion J M = η[M.X] := by
  apply (sheafToPresheaf J (Type w)).map_injective
  ext U x
  rfl

/-- The units inclusion of an internal monoid sheaf preserves multiplication. -/
@[reassoc]
theorem unitsInclusion_mul (M : Mon (Sheaf J (Type w))) :
    μ[(unitsGroup J M).X] ≫ unitsInclusion J M =
      (unitsInclusion J M ⊗ₘ unitsInclusion J M) ≫ μ[M.X] := by
  apply (sheafToPresheaf J (Type w)).map_injective
  ext U x
  rfl

/-- The units inclusion of an internal monoid sheaf is a monoid homomorphism. -/
instance unitsInclusion_isMonHom (M : Mon (Sheaf J (Type w))) :
    IsMonHom (unitsInclusion J M) :=
  ⟨unitsInclusion_one J M, unitsInclusion_mul J M⟩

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
@[reassoc]
theorem automorphismInclusion_one (X : Sheaf J (Type w)) [Closed X] :
    η[(automorphismGroup J X).X] ≫ automorphismInclusion J X = MonoidalClosed.id X :=
  unitsInclusion_one J (MonoidalClosed.endMon X)

/-- For any site and closed sheaf `X`, the automorphism inclusion carries
internal group multiplication to `MonoidalClosed.comp X X X`, first factor first. -/
@[reassoc]
theorem automorphismInclusion_mul (X : Sheaf J (Type w)) [Closed X] :
    μ[(automorphismGroup J X).X] ≫ automorphismInclusion J X =
      (automorphismInclusion J X ⊗ₘ automorphismInclusion J X) ≫
        MonoidalClosed.comp X X X :=
  unitsInclusion_mul J (MonoidalClosed.endMon X)

/-- The inclusion of automorphisms into internal endomorphisms is monic. -/
instance automorphismInclusion_mono (X : Sheaf J (Type w)) [Closed X] :
    Mono (automorphismInclusion J X) := unitsInclusion_mono J (MonoidalClosed.endMon X)

section YonedaCoordinates

variable [J.Subcanonical]

/-- On a subcanonical site, lifted Yoneda evaluation preserves multiplication
of generalized elements of a monoid sheaf `M : Mon (Sheaf J (Type (max v w)))`.
The value universe is exactly that of the lifted Yoneda object. -/
theorem monoidPoints_uliftYonedaEquiv_mul
    (M : Mon (Sheaf J (Type (max v w)))) (U : C)
    (f g : (GrothendieckTopology.uliftYoneda.{w} J).obj U ⟶ M.X) :
    GrothendieckTopology.uliftYonedaEquiv.{w} J (lift f g ≫ μ[M.X]) =
      (show (monoidPoints J M).obj (Opposite.op U) from
        GrothendieckTopology.uliftYonedaEquiv.{w} J f) *
      (show (monoidPoints J M).obj (Opposite.op U) from
        GrothendieckTopology.uliftYonedaEquiv.{w} J g) := rfl

/-- On a subcanonical site, the inverse lifted Yoneda equivalence sends
multiplication of probe sections of `M` to the internal multiplication
`lift (e.symm f) (e.symm g) ≫ μ[M.X]`. -/
theorem monoidPoints_uliftYonedaEquiv_symm_mul
    (M : Mon (Sheaf J (Type (max v w)))) (U : C)
    (f g : (monoidPoints J M).obj (Opposite.op U)) :
    let e := GrothendieckTopology.uliftYonedaEquiv.{w} (X := U) (F := M.X) J
    e.symm (f * g) = lift (e.symm f) (e.symm g) ≫ μ[M.X] := by
  let e : ((GrothendieckTopology.uliftYoneda.{w} J).obj U ⟶ M.X) ≃
      (monoidPoints J M).obj (Opposite.op U) := GrothendieckTopology.uliftYonedaEquiv.{w} J
  change e.symm (f * g) = lift (e.symm f) (e.symm g) ≫ μ[M.X]
  apply e.injective
  have hm : e (lift (e.symm f) (e.symm g) ≫ μ[M.X]) =
      e (e.symm f) * e (e.symm g) :=
    monoidPoints_uliftYonedaEquiv_mul J M U _ _
  rw [hm, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]

/-- On a subcanonical site, for a closed sheaf `X` with values in `Type (max v w)`,
uncurrying a product of probe-valued endomorphisms gives first `f`, then `g`,
with the represented probe retained as the second coordinate in both evaluations. -/
theorem endomorphismPoints_uncurry_mul
    (X : Sheaf J (Type (max v w))) [Closed X] (U : C)
    (f g : (monoidPoints J (MonoidalClosed.endMon X)).obj (Opposite.op U)) :
    let A := (GrothendieckTopology.uliftYoneda.{w} J).obj U
    let e : (A ⟶ (ihom X).obj X) ≃
        (monoidPoints J (MonoidalClosed.endMon X)).obj (Opposite.op U) :=
      GrothendieckTopology.uliftYonedaEquiv.{w} J
    let ev : (A ⟶ (ihom X).obj X) → (X ⊗ A ⟶ X) := MonoidalClosed.uncurry
    ev (e.symm (f * g)) = lift (ev (e.symm f)) (snd X A) ≫ ev (e.symm g) := by
  let A := (GrothendieckTopology.uliftYoneda.{w} J).obj U
  let e : (A ⟶ (ihom X).obj X) ≃
      (monoidPoints J (MonoidalClosed.endMon X)).obj (Opposite.op U) :=
    GrothendieckTopology.uliftYonedaEquiv.{w} J
  change MonoidalClosed.uncurry (e.symm (f * g)) =
    lift (MonoidalClosed.uncurry (e.symm f)) (snd X A) ≫
      MonoidalClosed.uncurry (e.symm g)
  have hm : e.symm (f * g) = lift (e.symm f) (e.symm g) ≫ MonoidalClosed.comp X X X :=
    monoidPoints_uliftYonedaEquiv_symm_mul J (MonoidalClosed.endMon X) U f g
  rw [hm]
  exact MonoidalClosed.uncurry_lift_comp (e.symm f) (e.symm g)

end YonedaCoordinates

end CategoryTheory.Sheaf
