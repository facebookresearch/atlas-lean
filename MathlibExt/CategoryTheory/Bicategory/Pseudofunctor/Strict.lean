/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Strict pseudofunctors between bicategories

Generic bicategory-level API for strict pseudofunctors: the `IsStrict`
predicate, strictness of the identity pseudofunctor, and closure of strict
pseudofunctors under composition.

This API lives here so bicategory consumers need not import tricategory data.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor

universe wA vA uA wB vB uB w₁ v₁ u₁

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]

/-- A pseudofunctor is strict when it preserves identities and composition on the nose
and its constraint isomorphisms are the corresponding `eqToIso`s. -/
structure IsStrict (F : A ⥤ᵖ B) : Prop where
  /-- Identities are preserved on the nose. -/
  map_id : ∀ a : A, F.map (𝟙 a) = 𝟙 (F.obj a)
  /-- The unit constraint is the corresponding `eqToIso`. -/
  mapId_eq : ∀ a : A, F.mapId a = eqToIso (map_id a)
  /-- Composition is preserved on the nose. -/
  map_comp : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) = F.map f ≫ F.map g
  /-- The composition constraint is the corresponding `eqToIso`. -/
  mapComp_eq : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c), F.mapComp f g = eqToIso (map_comp f g)

/-- The identity pseudofunctor is strict. -/
theorem isStrict_id : (Pseudofunctor.id A).IsStrict where
  map_id _ := rfl
  mapId_eq _ := rfl
  map_comp _ _ := rfl
  mapComp_eq _ _ := rfl

/-- Strict pseudofunctors are closed under composition. -/
theorem IsStrict.comp {C : Type u₁} [Bicategory.{w₁, v₁} C]
    (F : Pseudofunctor A B) (G : Pseudofunctor B C)
    (hF : F.IsStrict) (hG : G.IsStrict) : (F.comp G).IsStrict where
  map_id a := by
    change G.map (F.map (𝟙 a)) = 𝟙 (G.obj (F.obj a))
    rw [hF.map_id, hG.map_id]
  mapId_eq a := by
    change G.map₂Iso (F.mapId a) ≪≫ G.mapId (F.obj a) = eqToIso _
    rw [hF.mapId_eq, PrelaxFunctor.map₂Iso_eqToIso, hG.mapId_eq]
    rw [eqToIso_trans]
  map_comp f g := by
    change G.map (F.map (f ≫ g)) = G.map (F.map f) ≫ G.map (F.map g)
    rw [hF.map_comp, hG.map_comp]
  mapComp_eq f g := by
    change G.map₂Iso (F.mapComp f g) ≪≫ G.mapComp (F.map f) (F.map g) = eqToIso _
    rw [hF.mapComp_eq, PrelaxFunctor.map₂Iso_eqToIso, hG.mapComp_eq]
    rw [eqToIso_trans]

end Pseudofunctor

end CategoryTheory
