/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EvaluationAt

/-!
# Point evaluation as an ordinary importing client

The source, target, and parameter bicategories have independent object,
one-cell, and two-cell universes. Evaluation retains the complete reflexive
unit and composition isomorphisms, not only their object projections.
Postcomposition evaluates an arbitrary pseudofunctor-valued pseudofunctor.
-/

namespace CategoryTheory.Pseudofunctor.EvaluationAtImportIntegrity

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wC vC uC wD vD uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

section Point

variable (a : A)

example : StrictPseudofunctor (A ⥤ᵖ C) C := evaluationAt a

example (F : A ⥤ᵖ C) : (evaluationAt a).obj F = F.obj a := evaluationAt_obj a F

example {F G : A ⥤ᵖ C} (η : F ⟶ G) :
    (evaluationAt a).map η = η.app a := evaluationAt_map a η

example {F G : A ⥤ᵖ C} {η θ : F ⟶ G} (Γ : η ⟶ θ) :
    (evaluationAt a).map₂ Γ = Γ.as.app a := evaluationAt_map₂ a Γ

example (F : A ⥤ᵖ C) :
    (evaluationAt a).mapId F = Iso.refl (𝟙 (F.obj a)) := evaluationAt_mapId a F

example {F G H : A ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) :
    (evaluationAt a).mapComp η θ = Iso.refl (η.app a ≫ θ.app a) :=
  evaluationAt_mapComp a η θ

example (F G : A ⥤ᵖ C) :
    (evaluationAt a).toPseudofunctor.toPrelaxFunctor.mapFunctor F G =
      StrongTrans.appFunctor F G a := evaluationAt_mapFunctor a F G

example {F G : A ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) :
    (evaluationAt a).toPseudofunctor.map₂Iso e = modIsoApp e a :=
  evaluationAt_map₂Iso a e

example {F G : A ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) :
    ((evaluationAt a).toPseudofunctor.map₂Iso e).hom = (modIsoApp e a).hom :=
  congrArg Iso.hom (evaluationAt_map₂Iso a e)

example {F G : A ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) :
    ((evaluationAt a).toPseudofunctor.map₂Iso e).inv = (modIsoApp e a).inv :=
  congrArg Iso.inv (evaluationAt_map₂Iso a e)

end Point

section Postcomposition

variable (H : D ⥤ᵖ (A ⥤ᵖ C)) (a : A)

example : D ⥤ᵖ C := H.comp (evaluationAt a).toPseudofunctor

example (d : D) :
    (H.comp (evaluationAt a).toPseudofunctor).obj d = (H.obj d).obj a := rfl

example {d e : D} (f : d ⟶ e) :
    (H.comp (evaluationAt a).toPseudofunctor).map f = (H.map f).app a := rfl

example {d e : D} {f g : d ⟶ e} (σ : f ⟶ g) :
    (H.comp (evaluationAt a).toPseudofunctor).map₂ σ = (H.map₂ σ).as.app a := rfl

example (d : D) :
    (H.comp (evaluationAt a).toPseudofunctor).mapId d =
      (evaluationAt a).toPseudofunctor.map₂Iso (H.mapId d) ≪≫
        (evaluationAt a).mapId (H.obj d) := rfl

example {d e f : D} (p : d ⟶ e) (q : e ⟶ f) :
    (H.comp (evaluationAt a).toPseudofunctor).mapComp p q =
      (evaluationAt a).toPseudofunctor.map₂Iso (H.mapComp p q) ≪≫
        (evaluationAt a).mapComp (H.map p) (H.map q) := rfl

end Postcomposition

end CategoryTheory.Pseudofunctor.EvaluationAtImportIntegrity
