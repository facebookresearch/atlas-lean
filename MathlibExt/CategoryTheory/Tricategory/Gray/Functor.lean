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

public import MathlibExt.CategoryTheory.Tricategory.Gray
public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor

/-!
# Functors of component Gray-categories

A Gray-functor has an outer functor, strict hom two-functors with its
prescribed one-cell map, and preservation of both outer whiskerings in
both dimensions and of the entire tensorator Iso. The whiskering formulas
retain all outer composition endpoint transports. The tensorator's whole
heterogeneous equality expresses its equality after those proven endpoint
identifications, including the chosen inverse direction.
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory GrayCategoryStruct

universe uS vS wS xS uT vT wT xT

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable (S : Type uS) [GrayCategory.{xS, wS, vS} S]
  (T : Type uT) [GrayCategory.{xT, wT, vT} T]

/-- A full functor of component Gray-categories, preserving all original operations. -/
structure GrayFunctor where
  /-- The underlying functor on objects and one-cells. -/
  toFunctor : S ⥤ T
  /-- The strict hom two-functors with the prescribed one-cell map. -/
  hom (a b : S) : Gray.StrictFunctor (a ⟶ b) (toFunctor.obj a ⟶ toFunctor.obj b)
    (fun f => toFunctor.map f)
  map_whiskerL {a b c : S} (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    (hom a c).map (f ◁ₖ α) =
      eqToHom (toFunctor.map_comp f g) ≫ (toFunctor.map f ◁ₖ (hom b c).map α) ≫
        eqToHom (toFunctor.map_comp f h).symm
  map_whiskerR {a b c : S} {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    (hom a c).map (α ▷ₖ h) =
      eqToHom (toFunctor.map_comp f h) ≫ ((hom a b).map α ▷ₖ toFunctor.map h) ≫
        eqToHom (toFunctor.map_comp g h).symm
  map_whiskerL₃ {a b c : S} (f : a ⟶ b) {g h : b ⟶ c}
    {α β : g ⟶ h} (Γ : α ⟶ β) :
    (hom a c).map₂ (f ◁₃ₖ Γ) =
      eqToHom (map_whiskerL f α) ≫
        (eqToHom (toFunctor.map_comp f g) ◁
          ((toFunctor.map f ◁₃ₖ (hom b c).map₂ Γ) ▷
            eqToHom (toFunctor.map_comp f h).symm)) ≫
          eqToHom (map_whiskerL f β).symm
  map_whiskerR₃ {a b c : S} {f g : a ⟶ b} {α β : f ⟶ g}
    (Γ : α ⟶ β) (h : b ⟶ c) :
    (hom a c).map₂ (Γ ▷₃ₖ h) =
      eqToHom (map_whiskerR α h) ≫
        (eqToHom (toFunctor.map_comp f h) ◁
          (((hom a b).map₂ Γ ▷₃ₖ toFunctor.map h) ▷
            eqToHom (toFunctor.map_comp g h).symm)) ≫
          eqToHom (map_whiskerR β h).symm
  map_tensorator {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    HEq ((hom a c).map₂Iso (GrayCategory.tensorator η θ))
      (GrayCategory.tensorator ((hom a b).map η) ((hom b c).map θ))

namespace GrayFunctor

variable {S T}

/-- Both whole data functions determine a Gray-functor; all operation equations are propositions. -/
theorem ext {F G : GrayFunctor S T} (hFunctor : F.toFunctor = G.toFunctor)
    (hHom : ∀ a b : S, HEq (F.hom a b) (G.hom a b)) : F = G := by
  cases F with
  | mk FF HF FL FR FL₃ FR₃ FT =>
    cases G with
    | mk GF HG GL GR GL₃ GR₃ GT =>
      cases hFunctor
      have h : HF = HG := by
        funext a b
        exact eq_of_heq (hHom a b)
      cases h
      rfl

end GrayFunctor

end CategoryTheory
