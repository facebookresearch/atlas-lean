/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarGroupoidCompletionFunctor

/-!
# Extending functors through groupoid completion

If every evaluated category of Hom simplices of `D` is a groupoid, an enriched functor `F : C ⟶ D`
extends to the degreewise groupoid completion of `C`. The extensions in each degree commute with
simplex operators and give an enriched functor with object map `F.obj`. The completion unit followed
by this extension equals `F`.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion

variable {C D : Carrier.{u}} [∀ q, IsGroupoid (SSet.ScalarObject D q)]

/-- If every degreewise category of a simplicial category `D` is a groupoid, then for an enriched
functor `F : C ⟶ D` and degree `q`, the extension of its degreewise functor from the free
groupoid `category C q` to `SSet.ScalarObject D q`. -/
def scalarLift (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) : category C q ⥤ SSet.ScalarObject D q := by
  let _ : Groupoid (SSet.ScalarObject D q) := Groupoid.ofIsGroupoid
  exact FreeGroupoid.lift (SSet.scalarFunctor F q)

/-- If every degreewise category of `D` is a groupoid, then for `F : C ⟶ D`, degree `q` and object
`x`, its degreewise extension sends the completed vertex of `x` to the degree-`q` object
labeled `F.obj x`. -/
theorem scalarLift_vertex (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) (x : C) :
    (scalarLift F q).obj (vertex C q x) = SSet.ScalarObject.mk (Δ := q) (F.obj x) := rfl

/-- If every degreewise category of `D` is a groupoid, the degreewise extensions of `F : C ⟶ D`
commute with the completed source operators and the target simplex operators. -/
theorem scalarLift_operator (F : C ⟶ D) {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    operator C f ⋙ scalarLift F r = scalarLift F q ⋙ SSet.scalarOperator (C := D) f := by
  let _ : Groupoid (SSet.ScalarObject D q) := Groupoid.ofIsGroupoid
  let _ : Groupoid (SSet.ScalarObject D r) := Groupoid.ofIsGroupoid
  exact (FreeGroupoid.map_comp_lift (SSet.scalarOperator (C := C) f) (SSet.scalarFunctor F r)).trans
    ((congrArg FreeGroupoid.lift (SSet.scalarFunctor_operator F f)).trans
      (FreeGroupoid.lift_comp (SSet.scalarFunctor F q) (SSet.scalarOperator (C := D) f)))

/-- If every degreewise category of `D` is a groupoid, then for `F : C ⟶ D` and objects `x,y`, the
simplicial Hom map from the completed Hom at `x,y` to the Hom at `F.obj x,F.obj y`, induced by
the degreewise extensions. -/
def liftHom (F : C ⟶ D) (x y : C) : hom C x y ⟶ (F.obj x ⟶[SSet.{u}] F.obj y) where
  app q := ↾fun a => (scalarLift F q).map a
  naturality q r f := by
    ext a
    exact eq_of_heq (Functor.hcongr_hom (scalarLift_operator F f) a)

/-- If every degreewise category of `D` is a groupoid, an enriched functor `F : C ⟶ D` extends to
an enriched functor `object C ⟶ D` with object map `F.obj`. -/
def lift (F : C ⟶ D) : object C ⟶ D where
  obj := F.obj
  map := liftHom F
  map_id x := by
    ext q a
    exact (scalarLift F q).map_id (vertex C q x)
  map_comp x y z := by
    ext q a
    exact (scalarLift F q).map_comp a.1 a.2

/-- If every degreewise category of `D` is a groupoid, then for `F : C ⟶ D` and objects `x,y`, the
completion unit on their Hom followed by `liftHom F x y` equals `F.map x y`. -/
theorem unitHom_liftHom (F : C ⟶ D) (x y : C) : unitHom C x y ≫ liftHom F x y = F.map x y := by
  ext q a
  let _ : Groupoid (SSet.ScalarObject D q) := Groupoid.ofIsGroupoid
  exact FreeGroupoid.lift_map_homMk (SSet.scalarFunctor F q)
    (X := SSet.ScalarObject.mk (Δ := q) x) (Y := SSet.ScalarObject.mk (Δ := q) y) a

/-- If every degreewise category of `D` is a groupoid, then for any enriched functor `F : C ⟶ D`,
`unit C ≫ lift F = F`. -/
theorem unit_lift (F : C ⟶ D) : unit C ≫ lift F = F := by
  apply EnrichedFunctor.ext SSet.{u} (F := unit C ≫ lift F) (G := F) (fun _ => rfl)
  intro x y
  change (unitHom C x y ≫ liftHom F x y) ≫ eqToHom _ = F.map x y
  exact (congrArg (fun m => m ≫ eqToHom (rfl : (F.obj x ⟶[SSet.{u}] F.obj y) =
    (F.obj x ⟶[SSet.{u}] F.obj y))) (unitHom_liftHom F x y)).trans (Category.comp_id _)

/-- If every degreewise category of `D` is a groupoid, then for `F : C ⟶ D`, degree `q` and a
completed Hom simplex `a`, the Hom map of `lift F` sends `a` to `(scalarLift F q).map a`. -/
theorem lift_apply (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) (x y : C) (a : (hom C x y).obj q) :
    ((lift F).map x y).app q a = (scalarLift F q).map a := rfl

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
