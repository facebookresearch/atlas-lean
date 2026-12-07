/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Composition

/-! # Composition at independent bicategory universe levels -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CategoryTheory.Pseudofunctor.CompositionTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable (A : Type uA) [Bicategory.{wA, vA} A]
  (B : Type uB) [Bicategory.{wB, vB} B]
  (C : Type uC) [Bicategory.{wC, vC} C]

local instance : Bicategory ((A ⥤ᵖ B) × (B ⥤ᵖ C)) :=
  Bicategory.prod (A ⥤ᵖ B) (B ⥤ᵖ C)

example : ((A ⥤ᵖ B) × (B ⥤ᵖ C)) ⥤ᵖ (A ⥤ᵖ C) :=
  Composition.comp A B C

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (Composition.comp A B C).obj (F, G) = F.comp G := rfl

example {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C}
    (η : F ⟶ F') (θ : G ⟶ G') :
    (Composition.comp A B C).map ((η, θ) : (F, G) ⟶ (F', G')) =
      hcomp η θ := rfl

example {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C}
    {η η' : F ⟶ F'} {θ θ' : G ⟶ G'} (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    (Composition.comp A B C).map₂
        (f := ((η, θ) : (F, G) ⟶ (F', G')))
        (g := ((η', θ') : (F, G) ⟶ (F', G'))) (Γ, Δ) = hcompMod Γ Δ := rfl

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (Composition.comp A B C).mapId (F, G) = Composition.compMapId A B C F G := rfl

example {F F' F'' : A ⥤ᵖ B} {G G' G'' : B ⥤ᵖ C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') :
    (Composition.comp A B C).mapComp
        ((η, θ) : (F, G) ⟶ (F', G')) ((η', θ') : (F', G') ⟶ (F'', G'')) =
      Composition.compMapComp A B C η θ η' θ' := rfl

example {F F' F'' : A ⥤ᵖ B} {G G' G'' : B ⥤ᵖ C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') (a : A) :
    (Composition.compMapComp A B C η θ η' θ').hom.as.app a =
      (Composition.compMapCompApp A B C η θ η' θ' a).hom :=
  Composition.compMapComp_hom_app A B C η θ η' θ' a

example {F F' F'' : A ⥤ᵖ B} {G G' G'' : B ⥤ᵖ C}
    (η : F ⟶ F') (θ : G ⟶ G') (η' : F' ⟶ F'') (θ' : G' ⟶ G'') (a : A) :
    (Composition.compMapComp A B C η θ η' θ').inv.as.app a =
      (Composition.compMapCompApp A B C η θ η' θ' a).inv :=
  Composition.compMapComp_inv_app A B C η θ η' θ' a

example {X Y : (A ⥤ᵖ B) × (B ⥤ᵖ C)} (f : X ⟶ Y) :
    (Composition.comp A B C).map₂ (𝟙 f) = 𝟙 ((Composition.comp A B C).map f) :=
  (Composition.comp A B C).map₂_id f

example {X Y : (A ⥤ᵖ B) × (B ⥤ᵖ C)} {f g h : X ⟶ Y}
    (Γ : f ⟶ g) (Δ : g ⟶ h) :
    (Composition.comp A B C).map₂ (Γ ≫ Δ) =
      (Composition.comp A B C).map₂ Γ ≫ (Composition.comp A B C).map₂ Δ :=
  (Composition.comp A B C).map₂_comp Γ Δ

end CategoryTheory.Pseudofunctor.CompositionTests

#print axioms CategoryTheory.Pseudofunctor.Composition.comp
#print axioms CategoryTheory.Pseudofunctor.Composition.compMapId
#print axioms CategoryTheory.Pseudofunctor.Composition.compMapComp
#print axioms CategoryTheory.Pseudofunctor.Composition.compMapCompApp
#print axioms CategoryTheory.Pseudofunctor.Composition.compMapComp_hom_app
#print axioms CategoryTheory.Pseudofunctor.Composition.compMapComp_inv_app
