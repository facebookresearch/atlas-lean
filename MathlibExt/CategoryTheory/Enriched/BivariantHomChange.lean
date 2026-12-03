/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementEnrichedHomMap

/-!
# Full enriched Hom changes along two natural transformations

A source transformation and a target transformation induce a natural map
of full Hom bifunctors. The source and target equations retain their actual
functor maps and naturality squares. No invertibility or Hom comparison is
an input.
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

/-- Source naturality is the original σ square and the full Hom precomposition map. -/
theorem component_source {X X' : C} (f : X ⟶ X') (Y : C) :
    eHomWhiskerRight V (F.map f) (G.obj Y) ≫ component σ τ X Y =
      component σ τ X' Y ≫ eHomWhiskerRight V (F'.map f) (G'.obj Y) := by
  have hs := σ.naturality f
  change eHomWhiskerRight V (F.map f) (G.obj Y) ≫
      eHomWhiskerRight V (σ.app X) (G.obj Y) ≫
        eHomWhiskerLeft V (F'.obj X) (τ.app Y) =
    (eHomWhiskerRight V (σ.app X') (G.obj Y) ≫
      eHomWhiskerLeft V (F'.obj X') (τ.app Y)) ≫
        eHomWhiskerRight V (F'.map f) (G'.obj Y)
  calc
    _ = eHomWhiskerRight V (σ.app X ≫ F.map f) (G.obj Y) ≫
        eHomWhiskerLeft V (F'.obj X) (τ.app Y) := by
      rw [eHomWhiskerRight_comp]
      simp only [Category.assoc]
    _ = eHomWhiskerRight V (F'.map f ≫ σ.app X') (G.obj Y) ≫
        eHomWhiskerLeft V (F'.obj X) (τ.app Y) := by rw [hs]
    _ = eHomWhiskerRight V (σ.app X') (G.obj Y) ≫
        eHomWhiskerRight V (F'.map f) (G.obj Y) ≫
          eHomWhiskerLeft V (F'.obj X) (τ.app Y) := by
      rw [eHomWhiskerRight_comp]
      simp only [Category.assoc]
    _ = _ := by
      have he := eHom_whisker_exchange V (F'.map f) (τ.app Y)
      simpa only [Category.assoc] using
        congrArg (fun k => eHomWhiskerRight V (σ.app X') (G.obj Y) ≫ k) he.symm

/-- Target naturality is the original τ square and the full Hom postcomposition map. -/
theorem component_target (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    eHomWhiskerLeft V (F.obj X) (G.map g) ≫ component σ τ X Y' =
      component σ τ X Y ≫ eHomWhiskerLeft V (F'.obj X) (G'.map g) := by
  have ht := τ.naturality g
  change eHomWhiskerLeft V (F.obj X) (G.map g) ≫
      eHomWhiskerRight V (σ.app X) (G.obj Y') ≫
        eHomWhiskerLeft V (F'.obj X) (τ.app Y') =
    (eHomWhiskerRight V (σ.app X) (G.obj Y) ≫
      eHomWhiskerLeft V (F'.obj X) (τ.app Y)) ≫
        eHomWhiskerLeft V (F'.obj X) (G'.map g)
  calc
    _ = eHomWhiskerRight V (σ.app X) (G.obj Y) ≫
        eHomWhiskerLeft V (F'.obj X) (G.map g) ≫
          eHomWhiskerLeft V (F'.obj X) (τ.app Y') := by
      rw [← Category.assoc, eHom_whisker_exchange, Category.assoc]
    _ = eHomWhiskerRight V (σ.app X) (G.obj Y) ≫
        eHomWhiskerLeft V (F'.obj X) (G.map g ≫ τ.app Y') := by
      rw [eHomWhiskerLeft_comp]
    _ = eHomWhiskerRight V (σ.app X) (G.obj Y) ≫
        eHomWhiskerLeft V (F'.obj X) (τ.app Y ≫ G'.map g) := by rw [ht]
    _ = _ := by
      rw [eHomWhiskerLeft_comp]
      simp only [Category.assoc]

/-- The full source/target Hom bifunctor followed by the specified base functor. -/
def functor (P : V ⥤ W) (F G : C ⥤ C) : Cᵒᵖ ⥤ C ⥤ W :=
  HomotopicalAlgebra.ReplacementEnrichedHomMap.replacementHomFunctor (V := V) F G ⋙
    (Functor.whiskeringRight C V W).obj P

/-- The two original transformations induce a genuine natural transformation of bifunctors. -/
def change (P : V ⥤ W) : functor P F G ⟶ functor P F' G' where
  app X :=
    { app Y := P.map (component σ τ X.unop Y)
      naturality Y Y' g := by
        change P.map (eHomWhiskerLeft V (F.obj X.unop) (G.map g)) ≫
            P.map (component σ τ X.unop Y') =
          P.map (component σ τ X.unop Y) ≫
            P.map (eHomWhiskerLeft V (F'.obj X.unop) (G'.map g))
        rw [← P.map_comp, ← P.map_comp, component_target] }
  naturality X X' f := by
    ext Y
    change P.map (eHomWhiskerRight V (F.map f.unop) (G.obj Y)) ≫
        P.map (component σ τ X'.unop Y) =
      P.map (component σ τ X.unop Y) ≫
        P.map (eHomWhiskerRight V (F'.map f.unop) (G'.obj Y))
    rw [← P.map_comp, ← P.map_comp, component_source]

/-- Each component is the image of the original full V-Hom map. -/
theorem change_app (P : V ⥤ W) (X Y : C) :
    ((change σ τ P).app (op X)).app Y = P.map (component σ τ X Y) :=
  rfl

end CategoryTheory.Enriched.BivariantHomChange
