/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Full enriched Hom changes along two natural transformations

A source transformation and a target transformation induce a natural map
of full Hom bifunctors. The source and target equations retain their actual
functor maps, with naturality supplied by functor whiskering.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC uW vW

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.Enriched.BivariantHomChange

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  {C : Type uC} [Category.{vC} C] [EnrichedOrdinaryCategory V C]
  {W : Type uW} [Category.{vW} W]
  {F F' G G' : C ⥤ C} (σ : F' ⟶ F) (τ : G ⟶ G')

/-- The full Hom-object map from the original two transformation components. -/
def component (X Y : C) : (F.obj X ⟶[V] G.obj Y) ⟶ (F'.obj X ⟶[V] G'.obj Y) :=
  eHomWhiskerRight V (σ.app X) (G.obj Y) ≫
    eHomWhiskerLeft V (F'.obj X) (τ.app Y)

/-- The full source/target Hom bifunctor followed by the specified base functor. -/
def functor (P : V ⥤ W) (F G : C ⥤ C) : Cᵒᵖ ⥤ C ⥤ W :=
  (F.op ⋙ eHomFunctor V C ⋙ (Functor.whiskeringLeft C C V).obj G) ⋙
    (Functor.whiskeringRight C V W).obj P

/-- Contravariant source change and covariant target change, followed by `P`. -/
def change (P : V ⥤ W) : functor P F G ⟶ functor P F' G' :=
  Functor.whiskerRight
    (Functor.whiskerRight (NatTrans.op σ)
      (eHomFunctor V C ⋙ (Functor.whiskeringLeft C C V).obj G) ≫
      Functor.whiskerLeft (F'.op ⋙ eHomFunctor V C) ((Functor.whiskeringLeft C C V).map τ))
    ((Functor.whiskeringRight C V W).obj P)

/-- Each component is the image of the original full V-Hom map. -/
theorem change_app (P : V ⥤ W) (X Y : C) :
    ((change σ τ P).app (op X)).app Y = P.map (component σ τ X Y) :=
  rfl

/-- Composing two bivariant changes composes the source maps in reverse order. -/
theorem component_comp {F'' G'' : C ⥤ C} (σ' : F'' ⟶ F') (τ' : G' ⟶ G'') (X Y : C) :
    component (V := V) σ τ X Y ≫ component (V := V) σ' τ' X Y =
      component (V := V) (σ' ≫ σ) (τ ≫ τ') X Y := by
  simp only [component, NatTrans.comp_app, eHomWhiskerRight_comp, eHomWhiskerLeft_comp,
    Category.assoc]
  rw [eHom_whisker_exchange_assoc V (σ'.app X) (τ.app Y)]

end CategoryTheory.Enriched.BivariantHomChange
