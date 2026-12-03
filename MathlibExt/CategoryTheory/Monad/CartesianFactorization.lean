/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.NatTrans.CartesianMorphisms
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Factorizations from the unit of an idempotent monad

Let `T` be a monad whose multiplication is invertible. Write `E` for the morphisms `e` such that
`T.map e` is invertible, `(isomorphisms C).inverseImage T.toFunctor`, and `M` for
`T.η.cartesianMorphisms`, the morphisms `m : X ⟶ Y` with
`IsPullback m (T.η.app X) (T.η.app Y) (T.map m)`. A morphism `f : X ⟶ Y` factors through the
pullback `P` of `T.η.app Y` and `T.map f` as `pullback.lift f (T.η.app X) _ : X ⟶ P` followed by
`pullback.fst (T.η.app Y) (T.map f) : P ⟶ Y`. If that pullback exists and `T` preserves it, the
first map lies in `E` and the second in `M`. If `C` has pullbacks and `T` preserves them, `E` and
`M` form a weak factorization system in Mathlib's sense (`IsWeakFactorizationSystem E M`); its
lifts are unique by `NatTrans.eq_liftOfCartesian`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty

universe v u

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] (T : Monad C) [IsIso T.μ]

/-- If the multiplication of `T` is invertible, so is `T.η.app (T.obj X)`. -/
instance isIso_η_app_obj (X : C) : IsIso (T.η.app (T.obj X)) :=
  isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X)

/-- If the multiplication of `T` is invertible, so is `T.map (T.η.app X)`. -/
instance isIso_map_η_app (X : C) : IsIso (T.map (T.η.app X)) := by
  rw [T.map_unit_app X]
  infer_instance

section Factorization

variable {X Y : C} (f : X ⟶ Y) [HasPullback (T.η.app Y) (T.map f)]

/-- Given a pullback of `T.η.app Y` and `T.map f`, the map
`pullback.lift f (T.η.app X) _ : X ⟶ pullback (T.η.app Y) (T.map f)` with components `f` and
`T.η.app X`. -/
abbrev cartesianFactorizationLift : X ⟶ pullback (T.η.app Y) (T.map f) :=
  pullback.lift f (T.η.app X) (T.η.naturality f)

/-- If the multiplication of `T` is invertible and `T` preserves the pullback of `T.η.app Y` and
`T.map f`, then `T.map (pullback.snd (T.η.app Y) (T.map f))` is invertible. -/
theorem isIso_map_pullback_snd [PreservesLimit (cospan (T.η.app Y) (T.map f)) T.toFunctor] :
    IsIso (T.map (pullback.snd (T.η.app Y) (T.map f))) :=
  ((IsPullback.of_hasPullback (T.η.app Y) (T.map f)).map T.toFunctor).isIso_snd_of_isIso

/-- If the multiplication of `T` is invertible and `T` preserves the pullback of `T.η.app Y` and
`T.map f`, then `T.map (cartesianFactorizationLift T f)` is invertible. -/
theorem isIso_map_cartesianFactorizationLift
    [PreservesLimit (cospan (T.η.app Y) (T.map f)) T.toFunctor] :
    IsIso (T.map (cartesianFactorizationLift T f)) := by
  have := isIso_map_pullback_snd T f
  have h : T.map (cartesianFactorizationLift T f) ≫ T.map (pullback.snd _ _) =
      T.map (T.η.app X) := by
    rw [← T.map_comp, pullback.lift_snd]
  have : IsIso (T.map (cartesianFactorizationLift T f) ≫ T.map (pullback.snd _ _)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (T.map (pullback.snd (T.η.app Y) (T.map f)))

/-- If the multiplication of `T` is invertible and `T` preserves the pullback of `T.η.app Y` and
`T.map f`, then `pullback.fst (T.η.app Y) (T.map f)` lies in `T.η.cartesianMorphisms`. -/
theorem pullback_fst_mem_cartesianMorphisms
    [PreservesLimit (cospan (T.η.app Y) (T.map f)) T.toFunctor] :
    T.η.cartesianMorphisms (pullback.fst (T.η.app Y) (T.map f)) := by
  have := isIso_map_pullback_snd T f
  set P := pullback (T.η.app Y) (T.map f)
  set p : P ⟶ Y := pullback.fst (T.η.app Y) (T.map f)
  set s : P ⟶ T.obj X := pullback.snd (T.η.app Y) (T.map f)
  have hP : IsPullback p s (T.η.app Y) (T.map f) := IsPullback.of_hasPullback _ _
  have hTP : T.map p ≫ T.η.app (T.obj Y) = T.map s ≫ T.map (T.map f) := by
    rw [← T.map_unit_app, ← T.map_comp, ← T.map_comp, hP.w]
  have hnat : T.η.app (T.obj X) ≫ T.map (T.map f) = T.map f ≫ T.η.app (T.obj Y) :=
    (T.η.naturality (T.map f)).symm
  have hinv : inv (T.η.app (T.obj X)) ≫ T.map f =
      T.map (T.map f) ≫ inv (T.η.app (T.obj Y)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hbot : T.map p ≫ 𝟙 _ = (T.map s ≫ inv (T.η.app (T.obj X))) ≫ T.map f := by
    rw [Category.comp_id, Category.assoc, hinv, ← Category.assoc, ← hTP, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hsq : IsPullback (T.map p) (T.map s ≫ inv (T.η.app (T.obj X))) (𝟙 (T.obj Y))
      (T.map f) := IsPullback.of_vert_isIso ⟨hbot⟩
  have hns : s ≫ T.η.app (T.obj X) = T.η.app P ≫ T.map s := T.η.naturality s
  have hs : T.η.app P ≫ T.map s ≫ inv (T.η.app (T.obj X)) = s := by
    rw [← Category.assoc, ← hns, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have outer : IsPullback p (T.η.app P ≫ T.map s ≫ inv (T.η.app (T.obj X)))
      (T.η.app Y ≫ 𝟙 (T.obj Y)) (T.map f) := by
    rw [hs, Category.comp_id]
    exact hP
  exact outer.of_bot (T.η.naturality p) hsq

/-- If the multiplication of `T` is invertible and `T` preserves the pullback `P` of `T.η.app Y`
and `T.map f`, the factorization of `f` as `cartesianFactorizationLift T f : X ⟶ P`, which `T`
inverts, followed by `pullback.fst (T.η.app Y) (T.map f) : P ⟶ Y`, which lies in
`T.η.cartesianMorphisms`. -/
def cartesianMapFactorizationData
    [PreservesLimit (cospan (T.η.app Y) (T.map f)) T.toFunctor] :
    MapFactorizationData ((isomorphisms C).inverseImage T.toFunctor) T.η.cartesianMorphisms f where
  Z := pullback (T.η.app Y) (T.map f)
  i := cartesianFactorizationLift T f
  p := pullback.fst (T.η.app Y) (T.map f)
  fac := pullback.lift_fst _ _ _
  hi := isIso_map_cartesianFactorizationLift T f
  hp := pullback_fst_mem_cartesianMorphisms T f

end Factorization

/-- If the multiplication of `T` is invertible, `C` has pullbacks and `T` preserves them, every
morphism factors as a morphism inverted by `T` followed by a morphism of
`T.η.cartesianMorphisms`. -/
instance hasFactorization_cartesianMorphisms [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan T.toFunctor] :
    HasFactorization ((isomorphisms C).inverseImage T.toFunctor) T.η.cartesianMorphisms where
  nonempty_mapFactorizationData f := ⟨cartesianMapFactorizationData T f⟩

/-- If the multiplication of `T` is invertible, `C` has pullbacks and `T` preserves them, the
morphisms inverted by `T` and `T.η.cartesianMorphisms` form a weak factorization system; by
`NatTrans.eq_liftOfCartesian` its lifts are unique. -/
instance isWeakFactorizationSystem_cartesianMorphisms [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan T.toFunctor] :
    IsWeakFactorizationSystem ((isomorphisms C).inverseImage T.toFunctor)
      T.η.cartesianMorphisms :=
  IsWeakFactorizationSystem.mk' _ _ fun e m he hm ↦ by
    have : IsIso (T.map e) := he
    exact NatTrans.hasLiftingProperty_of_cartesianMorphisms T.η hm

end CategoryTheory.Monad
