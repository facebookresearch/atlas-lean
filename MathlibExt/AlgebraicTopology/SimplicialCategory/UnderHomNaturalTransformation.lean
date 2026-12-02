/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.UnderHomFunctor
import MathlibExt.AlgebraicTopology.SimplicialCategory.EnrichedHomEqualityTransport

/-!
# Root Hom maps of an under-category diagram

For a diagram `U : J ⥤ Under C` and objects `x,y` of a small simplicial category `C`, its root
functors give a natural transformation from the constant Hom at `x,y` to the diagram of Homs at
their images. For any cocone of `U`, these maps followed by the cocone Hom maps equal the root Hom
map at the cocone vertex. The indexing and Hom universes may differ.
-/

noncomputable section
universe u v w
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.UnderHom

variable {C : Carrier.{u}} {J : Type v} [Category.{w} J]
  (U : J ⥤ Under C) (x y : C)

/-- For objects `x,y` of `C` and a morphism `f : A ⟶ B` in `Under C`, the root Hom map `A.hom.map
x y` followed by the induced map of `f` equals `B.hom.map x y`. -/
theorem rootMap_triangle {A B : Under C} (f : A ⟶ B) :
    A.hom.map x y ≫ map C x y f = B.hom.map x y := by
  have h := EnrichedFunctor.homMap_transport_of_eq (Under.w f) x y
  let t := congrArg₂ (fun a b : B.right => a ⟶[SSet.{u}] b) (endpoint C f x) (endpoint C f y)
  change (A.hom.map x y ≫ f.right.map (A.hom.obj x) (A.hom.obj y)) ≫ eqToHom t =
    B.hom.map x y at h
  change A.hom.map x y ≫ (f.right.map (A.hom.obj x) (A.hom.obj y) ≫ eqToHom t) =
    B.hom.map x y
  exact (Category.assoc _ _ _).symm.trans h

/-- For a category `J`, a diagram `U : J ⥤ Under C` and objects `x,y` of `C`, the natural
transformation from the constant Hom at `x,y` to the diagram of Homs at their images, with
components `(U.obj i).hom.map x y`. -/
def sourceUnit : (Functor.const J).obj (x ⟶[SSet.{u}] y) ⟶ U ⋙ functor C x y where
  app i := (U.obj i).hom.map x y
  naturality _i _j f := (Category.id_comp _).trans (rootMap_triangle x y (U.map f)).symm

/-- For a diagram `U : J ⥤ Under C`, objects `x,y` and indexing object `i`, the component of
`sourceUnit U x y` is `(U.obj i).hom.map x y`. -/
theorem sourceUnit_app (i : J) : (sourceUnit U x y).app i = (U.obj i).hom.map x y := rfl

/-- For a diagram `U : J ⥤ Under C`, objects `x,y`, any cocone `s` of `U` and indexing object `i`,
the source-unit component followed by the induced cocone leg equals the root Hom map
`s.pt.hom.map x y`. -/
theorem sourceUnit_cocone (s : Cocone U) (i : J) :
    (sourceUnit U x y).app i ≫ ((functor C x y).mapCocone s).ι.app i =
      s.pt.hom.map x y :=
  rootMap_triangle x y (s.ι.app i)

end CategoryTheory.SimplicialEnrichment.UnderHom
