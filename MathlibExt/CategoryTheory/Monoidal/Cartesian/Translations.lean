/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Left translation by global monoid elements

A global element of a monoid object defines left translation. The parameter
and finite-product-preserving functor laws do not require inverses, so they
are stated for monoids rather than only for groups.
-/

@[expose] public section

namespace CategoryTheory.MonObj

open Category MonoidalCategory CartesianMonoidalCategory
open scoped MonObj CategoryTheory.Obj

universe v u v' u'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- For a monoid object `M` in a Cartesian monoidal category and a global
element `a : 𝟙_ C ⟶ M`, left translation is `(toUnit M ≫ a) * 𝟙 M`,
namely `x ↦ a * x`. -/
def leftTranslationByPoint (M : C) [MonObj M] (a : 𝟙_ C ⟶ M) : M ⟶ M :=
  (toUnit M ≫ a) * 𝟙 M

/-- For a global monoid element `a` and any probe map `q : W ⟶ M`,
postcomposing with left translation gives `(toUnit W ≫ a) * q`. -/
@[reassoc]
theorem comp_leftTranslationByPoint (M : C) [MonObj M] (a : 𝟙_ C ⟶ M)
    {W : C} (q : W ⟶ M) :
    q ≫ leftTranslationByPoint M a = (toUnit W ≫ a) * q := by
  simp [leftTranslationByPoint, comp_mul]

/-- A monoidal functor between Cartesian monoidal categories carries left
translation of a monoid object by `a` to left translation of its image
monoid by `ε F ≫ F.map a`. -/
theorem map_leftTranslationByPoint
    {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (M : C) [MonObj M] (a : 𝟙_ C ⟶ M) :
    F.map (leftTranslationByPoint M a) =
      leftTranslationByPoint (F.obj M) (Functor.LaxMonoidal.ε F ≫ F.map a) := by
  simp only [leftTranslationByPoint, Functor.map_mul, F.map_id, F.map_comp]
  congr 1
  rw [← Category.assoc, Functor.Monoidal.toUnit_ε]

end CategoryTheory.MonObj
