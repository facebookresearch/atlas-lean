/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp

/-!
# Group objects in functor categories

For any category `C` and Cartesian monoidal category `D`, group objects in
`C ⥤ D` are equivalent to functors `C ⥤ Grp D`. The monoid part is Mathlib's
`monFunctorCategoryEquivalence`; only the inverse and its two laws are added,
pointwise. Unit and counit have identity carriers. For `D = Type w`, composing
with Mathlib's `grpTypeEquivalenceGrp` identifies functors to bundled groups
with group objects in `C ⥤ Type w`.
-/

@[expose] public section

namespace CategoryTheory.Monoidal

open Category MonoidalCategory CartesianMonoidalCategory MonObj

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [CartesianMonoidalCategory D]

namespace GrpFunctorCategoryEquivalence

private theorem lift_app {F G H : C ⥤ D} (f : F ⟶ G) (g : F ⟶ H) (X : C) :
    (lift f g).app X = lift (f.app X) (g.app X) := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := congr_app (lift_fst f g) X
    change (lift f g).app X ≫ fst (G.obj X) (H.obj X) = f.app X at h
    exact h.trans (lift_fst _ _).symm
  · have h := congr_app (lift_snd f g) X
    change (lift f g).app X ≫ snd (G.obj X) (H.obj X) = g.app X at h
    exact h.trans (lift_snd _ _).symm

private theorem toUnit_app (F : C ⥤ D) (X : C) : (toUnit F).app X = toUnit (F.obj X) :=
  toUnit_unique _ _

/-- For a group object `A` in `C ⥤ D`, its value at `X` as a group object with
unit `η[A].app X`, multiplication `μ[A].app X`, and inverse `ι[A].app X`. -/
@[simps! X]
def functorObjObj (A : C ⥤ D) [GrpObj A] (X : C) : Grp D where
  X := A.obj X
  grp :=
    { __ := (MonFunctorCategoryEquivalence.functorObjObj A X).mon
      inv := ι[A].app X
      left_inv := by
        have h := congr_app (GrpObj.left_inv A) X
        simp only [NatTrans.comp_app, lift_app, toUnit_app, NatTrans.id_app] at h
        exact h
      right_inv := by
        have h := congr_app (GrpObj.right_inv A) X
        simp only [NatTrans.comp_app, lift_app, toUnit_app, NatTrans.id_app] at h
        exact h }

/-- The functor from group objects in `C ⥤ D` to functors `C ⥤ Grp D`, sending
`A` to its pointwise groups and a morphism to its components. -/
@[simps]
def functor : Grp (C ⥤ D) ⥤ C ⥤ Grp D where
  obj A :=
    { obj := functorObjObj A.X
      map f := Grp.homMk' ((MonFunctorCategoryEquivalence.functorObj A.X).map f)
      map_id X := Grp.hom_ext _ _ (A.X.map_id X)
      map_comp f g := Grp.hom_ext _ _ (A.X.map_comp f g) }
  map f :=
    { app X := Grp.homMk' ((MonFunctorCategoryEquivalence.functor.map f.hom).app X)
      naturality _ _ g := Grp.hom_ext _ _ (f.hom.hom.naturality g) }

/-- For `F : C ⥤ Grp D`, the group object in `C ⥤ D` whose underlying functor is
`F ⋙ Grp.forget D`, with pointwise unit, multiplication, and inverse. -/
@[simps! X]
def inverseObj (F : C ⥤ Grp D) : Grp (C ⥤ D) :=
  let M := (monFunctorCategoryEquivalence C D).inverse.obj (F ⋙ Grp.forget₂Mon D)
  let inv : M.X ⟶ M.X :=
    { app X := ι[(F.obj X).X]
      naturality _ _ f := (GrpObj.inv_hom (F.map f).hom.hom).symm }
  { X := M.X
    grp :=
      { __ := M.mon
        inv := inv
        left_inv := by
          ext X
          simp only [NatTrans.comp_app, lift_app, toUnit_app, NatTrans.id_app]
          exact GrpObj.left_inv (F.obj X).X
        right_inv := by
          ext X
          simp only [NatTrans.comp_app, lift_app, toUnit_app, NatTrans.id_app]
          exact GrpObj.right_inv (F.obj X).X } }

/-- The functor from `C ⥤ Grp D` to group objects in `C ⥤ D`, on morphisms the
whiskered monoid morphism. -/
@[simps]
def inverse : (C ⥤ Grp D) ⥤ Grp (C ⥤ D) where
  obj := inverseObj
  map α := Grp.homMk' <|
    (monFunctorCategoryEquivalence C D).inverse.map
      (Functor.whiskerRight α (Grp.forget₂Mon D))

/-- The unit of `grpFunctorCategoryEquivalence`: for `A : Grp (C ⥤ D)`, the
isomorphism `A ≅ inverse.obj (functor.obj A)` whose carrier is the identity of `A.X`. -/
def unitIso : 𝟭 (Grp (C ⥤ D)) ≅ functor ⋙ inverse :=
  NatIso.ofComponents
    (fun A ↦ Grp.mkIso (Iso.refl A.X) (Category.comp_id _)
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ μ[A.X]) (id_tensorHom_id A.X A.X).symm))))
    (fun _ ↦ Grp.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The counit of `grpFunctorCategoryEquivalence`: for `F : C ⥤ Grp D`, the
isomorphism `functor.obj (inverse.obj F) ≅ F` whose components have identity
carriers `𝟙 (F.obj X).X`. -/
def counitIso : inverse ⋙ functor ≅ 𝟭 (C ⥤ Grp D) :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun X ↦ Grp.mkIso (Iso.refl (F.obj X).X) (Category.comp_id _)
        ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ μ[(F.obj X).X]) (id_tensorHom_id (F.obj X).X (F.obj X).X).symm))))
      (fun _ ↦ Grp.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (fun _ ↦ NatTrans.ext (funext fun _ ↦
      Grp.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)))

end GrpFunctorCategoryEquivalence

open GrpFunctorCategoryEquivalence

/-- For a Cartesian monoidal `D`, group objects in `C ⥤ D` are equivalent to
functors `C ⥤ Grp D`: a group object goes to its pointwise groups, and a functor
to `F ⋙ Grp.forget D` with pointwise structure. Unit and counit have identity carriers. -/
def grpFunctorCategoryEquivalence : Grp (C ⥤ D) ≌ C ⥤ Grp D where
  functor := functor
  inverse := inverse
  unitIso := unitIso
  counitIso := counitIso
  functor_unitIso_comp _ := NatTrans.ext (funext fun _ ↦
    Grp.hom_ext _ _ (Category.comp_id _))

/-- For any category `C` and universe `w`, functors `C ⥤ GrpCat.{w}` are equivalent
to group objects in `C ⥤ Type w`: each bundled group is read as a group object in
`Type w` by `grpTypeEquivalenceGrp`, then the pointwise structure is internalized. -/
noncomputable def grpCatFunctorInternalization (C : Type u₁) [Category.{v₁} C] :
    (C ⥤ GrpCat.{w}) ≌ Grp (C ⥤ Type w) :=
  (grpTypeEquivalenceGrp.{w}.symm.congrRight).trans grpFunctorCategoryEquivalence.symm

end CategoryTheory.Monoidal
