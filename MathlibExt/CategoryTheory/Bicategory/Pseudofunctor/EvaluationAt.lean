/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp

/-!
# Strict evaluation of pseudofunctors at an object

The existing component functor on each hom category extends to a strict
pseudofunctor. Both object universes and both hom universes remain independent.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₀ v₀ u₀ w₁ v₁ u₁

variable {A : Type u₀} [instA : Bicategory.{w₀, v₀} A]
variable {C : Type u₁} [instC : Bicategory.{w₁, v₁} C]

/-- Evaluate at an object using the existing object, transformation and modification components. -/
def evaluationAt (a : A) : StrictPseudofunctor (A ⥤ᵖ C) C :=
  StrictPseudofunctor.mk'
    { obj := fun F => F.obj a
      map := fun eta => eta.app a
      map₂ := fun Gamma => Gamma.as.app a
      map₂_id := by intros; rfl
      map₂_comp := by intros; rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := by
        intro F G H eta theta theta' Gamma
        change eta.app a ◁ Gamma.as.app a =
          𝟙 (eta.app a ≫ theta.app a) ≫ eta.app a ◁ Gamma.as.app a ≫
            𝟙 (eta.app a ≫ theta'.app a)
        simp only [Category.id_comp, Category.comp_id]
      map₂_whisker_right := by
        intro F G H eta eta' Gamma theta
        change Gamma.as.app a ▷ theta.app a =
          𝟙 (eta.app a ≫ theta.app a) ≫ Gamma.as.app a ▷ theta.app a ≫
            𝟙 (eta'.app a ≫ theta.app a)
        simp only [Category.id_comp, Category.comp_id]
      map₂_left_unitor := by
        intro F G eta
        change (λ_ (eta.app a)).hom = 𝟙 (𝟙 (F.obj a) ≫ eta.app a) ≫ (λ_ (eta.app a)).hom
        simp only [Category.id_comp]
      map₂_right_unitor := by
        intro F G eta
        change (ρ_ (eta.app a)).hom = 𝟙 (eta.app a ≫ 𝟙 (G.obj a)) ≫ (ρ_ (eta.app a)).hom
        simp only [Category.id_comp]
      map₂_associator := by
        intro F G H I eta theta kappa
        change (α_ (eta.app a) (theta.app a) (kappa.app a)).hom =
          𝟙 ((eta.app a ≫ theta.app a) ≫ kappa.app a) ≫
            (α_ (eta.app a) (theta.app a) (kappa.app a)).hom ≫
              𝟙 (eta.app a ≫ (theta.app a ≫ kappa.app a))
        simp only [Category.id_comp, Category.comp_id] }

@[simp]
theorem evaluationAt_obj (a : A) (F : A ⥤ᵖ C) :
    (evaluationAt a).obj F = F.obj a := rfl

@[simp]
theorem evaluationAt_map (a : A) {F G : A ⥤ᵖ C} (eta : F ⟶ G) :
    (evaluationAt a).map eta = eta.app a := rfl

@[simp]
theorem evaluationAt_map₂ (a : A) {F G : A ⥤ᵖ C} {eta theta : F ⟶ G}
    (Gamma : eta ⟶ theta) : (evaluationAt a).map₂ Gamma = Gamma.as.app a := rfl

/-- The entire original identity comparison is reflexive. -/
@[simp]
theorem evaluationAt_mapId (a : A) (F : A ⥤ᵖ C) :
    (evaluationAt a).mapId F = Iso.refl (𝟙 (F.obj a)) := rfl

/-- The entire original composition comparison is reflexive. -/
@[simp]
theorem evaluationAt_mapComp (a : A) {F G H : A ⥤ᵖ C} (eta : F ⟶ G) (theta : G ⟶ H) :
    (evaluationAt a).mapComp eta theta = Iso.refl (eta.app a ≫ theta.app a) := rfl

/-- The hom functor is exactly the original component functor. -/
theorem evaluationAt_mapFunctor (a : A) (F G : A ⥤ᵖ C) :
    (evaluationAt a).toPseudofunctor.toPrelaxFunctor.mapFunctor F G =
      StrongTrans.appFunctor F G a := rfl

/-- Entire modification Isos retain both original point components. -/
theorem evaluationAt_map₂Iso (a : A) {F G : A ⥤ᵖ C} {eta theta : F ⟶ G}
    (e : eta ≅ theta) : (evaluationAt a).toPseudofunctor.map₂Iso e = modIsoApp e a := by
  exact StrongTrans.appFunctor_mapIso F G a e

#print axioms evaluationAt
#print axioms evaluationAt_mapFunctor
#print axioms evaluationAt_map₂Iso

end CategoryTheory.Pseudofunctor
