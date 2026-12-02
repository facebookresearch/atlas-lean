/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategoryFunctoriality
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory

/-!
# Hom objects of degreewise groupoid completion

For a small simplicial category `C`, the free groupoid on `SSet.ScalarObject C q` gives its
completed category in degree `q`. Simplex operators induce functors between these groupoids while
preserving object labels. Their Hom maps assemble into completed Hom simplicial sets between each
pair of objects of `C`.
-/

noncomputable section
universe u
open CategoryTheory Opposite

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion

variable (C : Carrier.{u})

/-- For a simplicial category `C` and degree `q`, the free groupoid on its evaluated category
`SSet.ScalarObject C q`. -/
abbrev category (q : SimplexCategoryᵒᵖ) := FreeGroupoid (SSet.ScalarObject C q)

/-- For a simplicial category `C`, degree `q` and object `x`, the image of the degree-`q` object
labeled `x` in the free groupoid. -/
abbrev vertex (q : SimplexCategoryᵒᵖ) (x : C) : category C q :=
  FreeGroupoid.mk (SSet.ScalarObject.mk (Δ := q) x)

/-- For a simplicial category `C`, degree `q` and objects `x,y`, the arrows between their images
in the completed degreewise category. -/
abbrev Hom (q : SimplexCategoryᵒᵖ) (x y : C) : Type u := vertex C q x ⟶ vertex C q y

/-- For a simplicial category `C` and simplex operator `f : q ⟶ r`, the functor between completed
degreewise categories induced by `SSet.scalarOperator f`. -/
def operator {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) : category C q ⥤ category C r :=
  FreeGroupoid.map (SSet.scalarOperator (C := C) f)

/-- For a simplex operator `f : q ⟶ r` and object `x` of `C`, the completed operator sends `vertex
C q x` to `vertex C r x`. -/
theorem operator_vertex {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) (x : C) :
    (operator C f).obj (vertex C q x) = vertex C r x := rfl

/-- For a simplicial category `C` and degree `q`, the completed identity operator is the identity
functor on `category C q`. -/
theorem operator_id (q : SimplexCategoryᵒᵖ) : operator C (𝟙 q) = 𝟭 (category C q) := by
  unfold operator
  rw [SSet.scalarOperator_id]
  exact FreeGroupoid.map_id _

/-- For a simplicial category `C` and composable simplex operators `f,g`, `operator C (f ≫ g) =
operator C f ⋙ operator C g`. -/
theorem operator_comp {q r s : SimplexCategoryᵒᵖ} (f : q ⟶ r) (g : r ⟶ s) :
    operator C (f ≫ g) = operator C f ⋙ operator C g := by
  unfold operator
  rw [SSet.scalarOperator_comp]
  exact FreeGroupoid.map_comp _ _

/-- For a simplex operator `f : q ⟶ r` and a completed arrow `a` between the images of `x,y`, its
image in the completed category in degree `r`. -/
def mapHom {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) {x y : C} (a : Hom C q x y) : Hom C r x y :=
  (operator C f).map a

/-- For a completed Hom arrow `a` in degree `q`, `mapHom C (𝟙 q) a = a`. -/
theorem mapHom_id (q : SimplexCategoryᵒᵖ) (x y : C) (a : Hom C q x y) : mapHom C (𝟙 q) a = a :=
  eq_of_heq (Functor.hcongr_hom (operator_id C q) a)

/-- For composable simplex operators `f,g` and a completed Hom arrow `a`, `mapHom C (f ≫ g) a =
mapHom C g (mapHom C f a)`. -/
theorem mapHom_comp {q r s : SimplexCategoryᵒᵖ} (f : q ⟶ r) (g : r ⟶ s)
    {x y : C} (a : Hom C q x y) : mapHom C (f ≫ g) a = mapHom C g (mapHom C f a) :=
  eq_of_heq (Functor.hcongr_hom (operator_comp C f g) a)

/-- For a simplicial category `C` and objects `x,y`, the simplicial set of completed degreewise
arrows between the images of `x,y`. -/
def hom (x y : C) : SSet.{u} where
  obj q := Hom C q x y
  map f := ↾fun a => mapHom C f a
  map_id q := by ext a; exact mapHom_id C q x y a
  map_comp f g := by ext a; exact mapHom_comp C f g a

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
