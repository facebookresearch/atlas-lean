/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarGroupoidCompletionEnrichment

/-!
# Unit of degreewise groupoid completion

For a small simplicial category `C`, the inclusions of its evaluated categories into their free
groupoids assemble into an enriched functor to its degreewise completion. Its object function is the
identity, and its Hom maps commute with every simplex operator.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion

variable (C : Carrier.{u})

/-- For a simplicial category `C` and degree `q`, the inclusion of `SSet.ScalarObject C q` into
its free groupoid. -/
abbrev scalarUnit (q : SimplexCategoryᵒᵖ) : SSet.ScalarObject C q ⥤ category C q :=
  FreeGroupoid.of (SSet.ScalarObject C q)

/-- For a simplicial category `C` and objects `x,y`, the simplicial map from their Hom object to
its degreewise groupoid completion, induced by the degreewise groupoid inclusions. -/
def unitHom (x y : C) : (x ⟶[SSet.{u}] y) ⟶ hom C x y where
  app q := ↾fun a => (scalarUnit C q).map (X := SSet.ScalarObject.mk (Δ := q) x)
    (Y := SSet.ScalarObject.mk (Δ := q) y) a
  naturality q r f := by
    ext a
    rfl

/-- For a simplicial category `C`, the enriched functor to its degreewise groupoid completion that
is identity on objects and acts on Hom simplices by the degreewise groupoid inclusions. -/
def unit : C ⟶ object C where
  obj x := x
  map := unitHom C
  map_id x := by
    ext q a
    exact (scalarUnit C q).map_id (SSet.ScalarObject.mk (Δ := q) x)
  map_comp x y z := by
    ext q a
    exact (scalarUnit C q).map_comp (X := SSet.ScalarObject.mk (Δ := q) x)
      (Y := SSet.ScalarObject.mk (Δ := q) y) (Z := SSet.ScalarObject.mk (Δ := q) z) a.1 a.2

/-- For an object `x` of a simplicial category `C`, the completion unit sends `x` to `x`. -/
theorem unit_obj (x : C) : (unit C).obj x = x := rfl

/-- For a simplicial category `C`, degree `q`, objects `x,y` and Hom simplex `a`, the Hom map of
the completion unit sends `a` to its image under the degreewise inclusion `scalarUnit C q`. -/
theorem unitHom_apply (q : SimplexCategoryᵒᵖ) (x y : C) (a : (x ⟶[SSet.{u}] y).obj q) :
    ((unit C).map x y).app q a =
      (scalarUnit C q).map (X := SSet.ScalarObject.mk (Δ := q) x)
        (Y := SSet.ScalarObject.mk (Δ := q) y) a := rfl

/-- For a simplicial category `C`, simplex operator `f : q ⟶ r`, objects `x,y` and degree-`q` Hom
simplex `a`, applying the completion unit after the Hom operator equals applying the completed
Hom operator after the completion unit. -/
theorem unitHom_operator {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) (x y : C)
    (a : (x ⟶[SSet.{u}] y).obj q) :
    (unitHom C x y).app r ((x ⟶[SSet.{u}] y).map f a) =
      mapHom C f ((unitHom C x y).app q a) := rfl

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
