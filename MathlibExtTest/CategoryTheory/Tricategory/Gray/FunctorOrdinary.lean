/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.Functor.Composition

/-!
# Ordinary-import checks for component Gray-functors

These checks use a plain import in a non-module client. They retain the prescribed
one-cell map of each strict hom functor, both outer whiskerings in both higher
dimensions, and preservation of the entire tensorator isomorphism. Composition is
checked in the order `F` followed by `G`, on objects and in every cell dimension.
The examples use arbitrary component Gray-categories; they do not assert a tensor
product or an enriched comparison.
-/

namespace CategoryTheory.GrayFunctorOrdinary

open Category Bicategory GrayCategoryStruct

universe uS vS wS xS uT vT wT xT uU vU wU xU uV vV wV xV

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

variable {S : Type uS} [GrayCategory.{xS, wS, vS} S]
  {T : Type uT} [GrayCategory.{xT, wT, vT} T]
  {U : Type uU} [GrayCategory.{xU, wU, vU} U]
  {V : Type uV} [GrayCategory.{xV, wV, vV} V]

-- The hom object map is the actual map of the underlying outer functor.
example (F : GrayFunctor S T) (a b : S) :
    Gray.StrictFunctor (a ⟶ b) (F.toFunctor.obj a ⟶ F.toFunctor.obj b)
      (fun f => F.toFunctor.map f) := F.hom a b

example (F : GrayFunctor S T) {a b : S} {f g : a ⟶ b} (η : f ⟶ g) :
    F.toFunctor.map f ⟶ F.toFunctor.map g := (F.hom a b).map η

example (F : GrayFunctor S T) {a b : S} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    (F.hom a b).map η ⟶ (F.hom a b).map θ := (F.hom a b).map₂ Γ

example (F : GrayFunctor S T) {a b : S} {f g : a ⟶ b} (Ξ : f ≅ g) :
    F.toFunctor.map f ≅ F.toFunctor.map g where
  hom := (F.hom a b).map Ξ.hom
  inv := (F.hom a b).map Ξ.inv
  hom_inv_id := by
    rw [← (F.hom a b).map_comp, Ξ.hom_inv_id, (F.hom a b).map_id]
  inv_hom_id := by
    rw [← (F.hom a b).map_comp, Ξ.inv_hom_id, (F.hom a b).map_id]

-- Each outer whiskering keeps both ordinary-composition endpoint transports.
example (F : GrayFunctor S T) {a b c : S} (f : a ⟶ b)
    {g h : b ⟶ c} (α : g ⟶ h) :
    (F.hom a c).map (f ◁ₖ α) =
      eqToHom (F.toFunctor.map_comp f g) ≫ (F.toFunctor.map f ◁ₖ (F.hom b c).map α) ≫
        eqToHom (F.toFunctor.map_comp f h).symm := F.map_whiskerL f α

example (F : GrayFunctor S T) {a b c : S} {f g : a ⟶ b}
    (α : f ⟶ g) (h : b ⟶ c) :
    (F.hom a c).map (α ▷ₖ h) =
      eqToHom (F.toFunctor.map_comp f h) ≫ ((F.hom a b).map α ▷ₖ F.toFunctor.map h) ≫
        eqToHom (F.toFunctor.map_comp g h).symm := F.map_whiskerR α h

example (F : GrayFunctor S T) {a b c : S} (f : a ⟶ b)
    {g h : b ⟶ c} {α β : g ⟶ h} (Γ : α ⟶ β) :
    (F.hom a c).map₂ (f ◁₃ₖ Γ) =
      eqToHom (F.map_whiskerL f α) ≫
        (eqToHom (F.toFunctor.map_comp f g) ◁
          ((F.toFunctor.map f ◁₃ₖ (F.hom b c).map₂ Γ) ▷
            eqToHom (F.toFunctor.map_comp f h).symm)) ≫
          eqToHom (F.map_whiskerL f β).symm := F.map_whiskerL₃ f Γ

example (F : GrayFunctor S T) {a b c : S} {f g : a ⟶ b}
    {α β : f ⟶ g} (Γ : α ⟶ β) (h : b ⟶ c) :
    (F.hom a c).map₂ (Γ ▷₃ₖ h) =
      eqToHom (F.map_whiskerR α h) ≫
        (eqToHom (F.toFunctor.map_comp f h) ◁
          (((F.hom a b).map₂ Γ ▷₃ₖ F.toFunctor.map h) ▷
            eqToHom (F.toFunctor.map_comp g h).symm)) ≫
          eqToHom (F.map_whiskerR β h).symm := F.map_whiskerR₃ Γ h

-- The whole Iso is compared, not only its forward morphism.
example (F : GrayFunctor S T) {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    HEq ((F.hom a c).map₂Iso (GrayCategory.tensorator η θ))
      (GrayCategory.tensorator ((F.hom a b).map η) ((F.hom b c).map θ)) :=
  F.map_tensorator η θ

example {F G : GrayFunctor S T} (hFunctor : F.toFunctor = G.toFunctor)
    (hHom : ∀ a b : S, HEq (F.hom a b) (G.hom a b)) : F = G :=
  GrayFunctor.ext hFunctor hHom

-- Reconstruct the entire datum, including all five preservation equations.
example (F : GrayFunctor S T) :
    ({ toFunctor := F.toFunctor
       hom := F.hom
       map_whiskerL := F.map_whiskerL
       map_whiskerR := F.map_whiskerR
       map_whiskerL₃ := F.map_whiskerL₃
       map_whiskerR₃ := F.map_whiskerR₃
       map_tensorator := F.map_tensorator } : GrayFunctor S T) = F := by
  cases F
  rfl

example : GrayFunctor S S := GrayFunctor.id S

example : (GrayFunctor.id S).toFunctor = 𝟭 S := GrayFunctor.id_toFunctor S

example (a b : S) : (GrayFunctor.id S).hom a b = Gray.StrictFunctor.id :=
  GrayFunctor.id_hom S a b

example (a : S) : (GrayFunctor.id S).toFunctor.obj a = a := rfl

example {a b : S} (f : a ⟶ b) : (GrayFunctor.id S).toFunctor.map f = f := rfl

example {a b : S} {f g : a ⟶ b} (η : f ⟶ g) :
    ((GrayFunctor.id S).hom a b).map η = η := rfl

example {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    ((GrayFunctor.id S).hom a b).map₂ Γ = Γ := rfl

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    HEq (((GrayFunctor.id S).hom a c).map₂Iso (GrayCategory.tensorator η θ))
      (GrayCategory.tensorator η θ) := (GrayFunctor.id S).map_tensorator η θ

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ((GrayFunctor.id S).hom a c).map₂ (GrayCategory.tensorator η θ).hom =
      (GrayCategory.tensorator η θ).hom := rfl

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ((GrayFunctor.id S).hom a c).map₂ (GrayCategory.tensorator η θ).inv =
      (GrayCategory.tensorator η θ).inv := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) : GrayFunctor S U :=
  GrayFunctor.comp F G

example (F : GrayFunctor S T) (G : GrayFunctor T U) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := GrayFunctor.comp_toFunctor F G

example (F : GrayFunctor S T) (G : GrayFunctor T U) (a b : S) :
    (F.comp G).hom a b =
      (F.hom a b).comp (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)) :=
  GrayFunctor.comp_hom F G a b

example (F : GrayFunctor S T) (G : GrayFunctor T U) (a : S) :
    (F.comp G).toFunctor.obj a = G.toFunctor.obj (F.toFunctor.obj a) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b : S} (f : a ⟶ b) :
    (F.comp G).toFunctor.map f = G.toFunctor.map (F.toFunctor.map f) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b : S}
    {f g : a ⟶ b} (η : f ⟶ g) :
    ((F.comp G).hom a b).map η =
      (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map ((F.hom a b).map η) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b : S}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    ((F.comp G).hom a b).map₂ Γ =
      (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map₂ ((F.hom a b).map₂ Γ) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b : S}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Ξ : η ≅ θ) :
    ((F.comp G).hom a b).map₂Iso Ξ =
      (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map₂Iso ((F.hom a b).map₂Iso Ξ) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b : S}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Ξ : η ≅ θ) :
    ((F.comp G).hom a b).map₂ Ξ.hom =
      (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map₂ ((F.hom a b).map₂ Ξ.hom) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b : S}
    {f g : a ⟶ b} {η θ : f ⟶ g} (Ξ : η ≅ θ) :
    ((F.comp G).hom a b).map₂ Ξ.inv =
      (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map₂ ((F.hom a b).map₂ Ξ.inv) := rfl

example (F : GrayFunctor S T) (G : GrayFunctor T U) {a b c : S}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    HEq (((F.comp G).hom a c).map₂Iso (GrayCategory.tensorator η θ))
      (GrayCategory.tensorator (((F.comp G).hom a b).map η)
        (((F.comp G).hom b c).map θ)) := (F.comp G).map_tensorator η θ

example (F : GrayFunctor S T) : (GrayFunctor.id S).comp F = F := GrayFunctor.id_comp F

example (F : GrayFunctor S T) : F.comp (GrayFunctor.id T) = F := GrayFunctor.comp_id F

example (F : GrayFunctor S T) (G : GrayFunctor T U) (H : GrayFunctor U V) :
    (F.comp G).comp H = F.comp (G.comp H) := GrayFunctor.assoc F G H

example (F : GrayFunctor S T) (G : GrayFunctor T U) :
    ((GrayFunctor.id S).comp F).comp (G.comp (GrayFunctor.id U)) = F.comp G := by
  simp only [GrayFunctor.id_comp, GrayFunctor.comp_id]

end CategoryTheory.GrayFunctorOrdinary
