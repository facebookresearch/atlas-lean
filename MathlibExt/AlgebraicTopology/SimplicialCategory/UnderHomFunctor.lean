/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import MathlibExt.CategoryTheory.Enriched.HomEqualityTransport
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Hom functors on under-categories

For a small simplicial category `C` and objects `x,y`, a functor out of `C` determines the Hom
simplicial set between their images. A morphism in `Under C` induces a map between these Hom
objects, using its commuting triangle to identify the target endpoints. This construction preserves
identities and composition.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.UnderHom

variable (C : Carrier.{u}) (x y : C)

/-- For a simplicial category `C`, objects `x,y` and an enriched functor `U.hom` out of `C`, the
Hom simplicial set between `U.hom.obj x` and `U.hom.obj y`. -/
abbrev object (U : Under C) : SSet.{u} := U.hom.obj x ⟶[SSet.{u}] U.hom.obj y

/-- For a morphism `f : U ⟶ V` in `Under C` and object `a` of `C`, its commuting triangle gives
`f.right.obj (U.hom.obj a) = V.hom.obj a`. -/
theorem endpoint {U V : Under C} (f : U ⟶ V) (a : C) :
    f.right.obj (U.hom.obj a) = V.hom.obj a :=
  congrArg (fun F : C ⟶ V.right => F.obj a) (Under.w f)

/-- For objects `x,y` of `C` and a morphism `f : U ⟶ V` in `Under C`, the Hom map of `f.right` at
their images, followed by equality transport along the under-category triangle. -/
def map {U V : Under C} (f : U ⟶ V) : object C x y U ⟶ object C x y V :=
  f.right.map (U.hom.obj x) (U.hom.obj y) ≫
    eqToHom (congrArg₂ (fun a b : V.right => a ⟶[SSet.{u}] b) (endpoint C f x) (endpoint C f y))

/-- For objects `x,y` of `C` and `U : Under C`, the induced Hom map of `𝟙 U` is the identity on
`object C x y U`. -/
theorem map_id (U : Under C) : map C x y (𝟙 U) = 𝟙 (object C x y U) := by
  let t : object C x y U = object C x y U :=
    congrArg₂ (fun a b : U.right => a ⟶[SSet.{u}] b) (endpoint C (𝟙 U) x) (endpoint C (𝟙 U) y)
  change 𝟙 (object C x y U) ≫ eqToHom t = 𝟙 (object C x y U)
  rw [eqToHom_refl, Category.comp_id]

/-- For objects `x,y` of `C` and composable under-category maps `f,g`, the induced Hom map of `f ≫
g` is the composite of their induced Hom maps. -/
theorem map_comp {U V W : Under C} (f : U ⟶ V) (g : V ⟶ W) :
    map C x y (f ≫ g) = map C x y f ≫ map C x y g := by
  let tf := congrArg₂ (fun a b : V.right => a ⟶[SSet.{u}] b) (endpoint C f x) (endpoint C f y)
  let tg := congrArg₂ (fun a b : W.right => a ⟶[SSet.{u}] b) (endpoint C g x) (endpoint C g y)
  let tr := congrArg₂ (fun a b : W.right => a ⟶[SSet.{u}] b)
    (congrArg g.right.obj (endpoint C f x)) (congrArg g.right.obj (endpoint C f y))
  let tc := congrArg₂ (fun a b : W.right => a ⟶[SSet.{u}] b) (endpoint C (f ≫
    g) x) (endpoint C (f ≫ g) y)
  have ht : eqToHom tf ≫ g.right.map (V.hom.obj x) (V.hom.obj y) =
      g.right.map (f.right.obj (U.hom.obj x)) (f.right.obj (U.hom.obj y)) ≫ eqToHom tr :=
    (EnrichedHomEqualityTransport.functor_map g.right (endpoint C f x) (endpoint C f y)).symm
  have h := congrArg (fun a => f.right.map (U.hom.obj x) (U.hom.obj y) ≫ a ≫ eqToHom tg) ht
  change (f.right.map (U.hom.obj x) (U.hom.obj y) ≫
    g.right.map (f.right.obj (U.hom.obj x)) (f.right.obj (U.hom.obj y))) ≫ eqToHom tc =
      (f.right.map (U.hom.obj x) (U.hom.obj y) ≫ eqToHom tf) ≫
        (g.right.map (V.hom.obj x) (V.hom.obj y) ≫ eqToHom tg)
  simpa only [Category.assoc, eqToHom_trans] using h.symm

/-- For a small simplicial category `C` and objects `x,y`, the functor from `Under C` to
simplicial sets that takes Hom objects between the images of `x,y`. -/
def functor : Under C ⥤ SSet.{u} where
  obj := object C x y
  map := map C x y
  map_id := map_id C x y
  map_comp := map_comp C x y

/-- For a morphism `f` in `Under C`, the map of the Hom functor at `x,y` equals `map C x y f`. -/
theorem functor_map {U V : Under C} (f : U ⟶ V) :
    (functor C x y).map f = map C x y f := rfl

end CategoryTheory.SimplicialEnrichment.UnderHom
