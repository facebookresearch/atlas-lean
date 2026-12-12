/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentEnrichedIdentityComparison

/-!
# The canonical closed comparison preserves the entire enriched composition

Actual evaluation, inverse product comparison, and monoidal associativity
identify the original three-object composition. All object and Hom
universes remain independent.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesFiniteProducts F]

/-- The same canonical Hom mate preserves composition through its actual inverse product map. -/
@[reassoc] theorem comparison_enrichedComposition (A B X : C) :
    inv (prodComparison F ((ihom A).obj B) ((ihom B).obj X)) ≫
        F.map (MonoidalClosed.comp A B X) ≫ (comparison F A).app X =
      ((comparison F A).app B ⊗ₘ (comparison F B).app X) ≫
        MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj X) := by
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  have hμ (Y Z : C) : Functor.LaxMonoidal.μ F Y Z = inv (prodComparison F Y Z) := by
    rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
    apply IsIso.eq_inv_of_hom_inv_id
    rw [← prodComparisonIso_hom]
    exact Iso.hom_inv_id _
  rw [MonoidalClosed.comp_eq, comparison_curry]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left,
    MonoidalClosed.comp_eq, uncurry_curry]
  simp only [MonoidalClosed.compTranspose_eq, F.map_comp, Functor.comp_obj]
  conv_rhs =>
    rw [tensorHom_def, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      comparison_evaluation, comp_whiskerRight, Category.assoc]
    simp only [Functor.id_obj]
    rw [comparison_evaluation]
  simp only [← hμ]
  rw [Functor.LaxMonoidal.associativity_inv_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc]

end CategoryTheory.MonoidalClosedComparison
