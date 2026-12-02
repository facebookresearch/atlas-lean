/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.UnderHomFunctor
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Hom diagrams on under-categories

For a diagram `F : J ⥤ Carrier` on a small category `J` and object `j`, the functor from `Under j`
to `Under (F.obj j)` sends an arrow out of `j` to its image under `F`. Evaluating Hom objects at the
images of two objects of `F.obj j` gives a diagram of simplicial sets on `Under j`.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FilteredUnderHom

variable {J : Type u} [Category.{u} J] (F : J ⥤ Carrier.{u}) (j : J)

/-- For a diagram `F` of small simplicial categories and object `j` of its small indexing
category, the induced functor `Under j ⥤ Under (F.obj j)` sending each arrow to its image
under `F`. -/
def sourceDiagram : Under j ⥤ Under (F.obj j) where
  obj a := Under.mk (F.map a.hom)
  map f := Under.homMk (F.map f.right)
    ((F.map_comp _ _).symm.trans (congrArg F.map (Under.w f)))
  map_id a := by
    apply Under.UnderMorphism.ext
    exact F.map_id a.right
  map_comp f g := by
    apply Under.UnderMorphism.ext
    exact F.map_comp f.right g.right

/-- For a diagram `F`, an indexing object `j` and objects `x,y` of `F.obj j`, the simplicial-set
diagram on `Under j` evaluating Homs between their images at each stage. -/
def homDiagram (x y : F.obj j) : Under j ⥤ SSet.{u} :=
  sourceDiagram F j ⋙ UnderHom.functor (F.obj j) x y

/-- For objects `x,y` of `F.obj j` and an arrow `a` in `Under j`, the Hom diagram at `a` is the
Hom simplicial set between `(F.map a.hom).obj x` and `(F.map a.hom).obj y`. -/
theorem homDiagram_obj (x y : F.obj j) (a : Under j) :
    (homDiagram F j x y).obj a = ((F.map a.hom).obj x ⟶[SSet.{u}] (F.map a.hom).obj y) := rfl

end CategoryTheory.SimplicialEnrichment.FilteredUnderHom
