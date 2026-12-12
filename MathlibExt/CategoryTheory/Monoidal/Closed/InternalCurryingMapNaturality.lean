/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingSourceNaturality
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Whole internal currying retains both source arrows and the target arrow

The three proved original naturality squares combine through the literal
tensor of the two source arrows. All maps are whole internal-Hom maps and
all category/Hom universes remain independent.
-/

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- Both original source arrows and the target arrow act through the SAME entire internal currying map. -/
@[reassoc] theorem currying_map {A A' B B' X X' : C} (a : A' ⟶ A) (b : B' ⟶ B) (x : X ⟶ X') :
    (pre (a ⊗ₘ b)).app X ≫ (ihom (A' ⊗ B')).map x ≫ (ihomCurryIso A' B' X').hom =
      (ihomCurryIso A B X).hom ≫ (pre b).app ((ihom A).obj X) ≫
        (ihom B').map ((pre a).app X ≫ (ihom A').map x) := by
  rw [ihomCurryIso_hom, ihomCurryIso_hom,
    ihomCurry_naturality, tensorHom_def, pre_map, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [ihomCurry_naturality_first_assoc, ihomCurry_naturality_second_assoc, ← (ihom B').map_comp]

end CategoryTheory.MonoidalClosedComparison
