/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentProductComparison

/-!
# Actual canonical closed comparison evaluation with original isomorphism legs

The same canonical mate is changed by genuine source, target and represented
object isomorphisms. Its evaluation is the original inverse product map
and original evaluated source morphism, with every isomorphism leg retained.
The two category and Hom universes remain independent.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [PreservesFiniteProducts F]

/-- The actual canonical comparison keeps all three original isomorphism legs and represented source map. -/
def comparisonAfterIsos (A B H : C) (A' B' H' : D)
    (a : F.obj A ≅ A') (b : F.obj B ≅ B') (h : F.obj H ≅ H') (j : H ⟶ (ihom A).obj B) :
    H' ⟶ (ihom A').obj B' :=
  h.inv ≫ F.map j ≫ (comparison F A).app B ≫ (pre a.inv).app (F.obj B) ≫ (ihom A').map b.hom

/-- Evaluating the SAME actual comparison is the original source evaluation with all product and isomorphism legs. -/
theorem comparisonAfterIsos_evaluation (A B H : C) (A' B' H' : D)
    (a : F.obj A ≅ A') (b : F.obj B ≅ B') (h : F.obj H ≅ H') (j : H ⟶ (ihom A).obj B) :
    (A' ◁ comparisonAfterIsos F A B H A' B' H' a b h j) ≫ (ihom.ev A').app B' =
      (a.inv ⊗ₘ h.inv) ≫ inv (prodComparison F A H) ≫ F.map (uncurry j) ≫ b.hom := by
  change uncurry (comparisonAfterIsos F A B H A' B' H' a b h j) = _
  simp only [comparisonAfterIsos, ← Category.assoc]
  rw [uncurry_natural_right, uncurry_pre_app, uncurry_natural_left, comparison_uncurry, whiskerLeft_comp]
  simp only [tensorHom_def, Category.assoc]
  rw [← prodComparison_inv_natural_whiskerLeft_assoc, uncurry_eq, F.map_comp, Category.assoc]

end CategoryTheory.MonoidalClosedComparison
