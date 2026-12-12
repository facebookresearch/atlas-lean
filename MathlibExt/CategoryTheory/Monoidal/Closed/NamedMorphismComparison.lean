/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentEnrichedIdentityComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.ComparisonEvaluationIsos
import MathlibExt.CategoryTheory.Monoidal.Closed.GlobalElements

/-!
# Original named morphisms through the canonical closed comparison

The actual unit and Hom comparison transport every named original morphism.
Changing source, target and represented-object isomorphisms retains all
their literal legs. No identity-preservation outcome is supplied.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory


namespace CategoryTheory.MonoidalClosedComparison

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesFiniteProducts F]

/-- The actual unit comparison and canonical closed mate transport every original named morphism. -/
@[reassoc] theorem comparison_namedMorphism {A B : C} (f : A ⟶ B) :
    inv (terminalComparison F) ≫ F.map (curry' f) ≫ (comparison F A).app B =
      curry' (F.map f) := by
  have hf : curry' f = MonoidalClosed.id A ≫ (ihom A).map f := by
    simpa only [Category.id_comp, curry'_id] using (curry'_ihom_map (𝟙 A) f).symm
  rw [hf, F.map_comp, Category.assoc, comparison_target, comparison_identity_assoc]
  simpa only [Category.id_comp, curry'_id] using curry'_ihom_map (𝟙 (F.obj A)) (F.map f)

/-- Every genuine original name retains source, target, realization and unit legs under the same comparison. -/
theorem comparisonAfterIsos_namedMorphism (A B H : C) (A' B' H' : D)
    (a : F.obj A ≅ A') (b : F.obj B ≅ B') (h : F.obj H ≅ H')
    (j : H ⟶ (ihom A).obj B) (f : A ⟶ B) (g : 𝟙_ C ⟶ H)
    (hg : g ≫ j = curry' f) :
    inv (terminalComparison F) ≫ F.map g ≫ h.hom ≫
        comparisonAfterIsos F A B H A' B' H' a b h j =
      curry' (a.inv ≫ F.map f ≫ b.hom) := by
  simp only [comparisonAfterIsos, Iso.hom_inv_id_assoc]
  rw [← F.map_comp_assoc, hg, comparison_namedMorphism_assoc, ← curry'_pre_assoc a.inv (F.map f),
    curry'_ihom_map]
  rw [Category.assoc]

end CategoryTheory.MonoidalClosedComparison
