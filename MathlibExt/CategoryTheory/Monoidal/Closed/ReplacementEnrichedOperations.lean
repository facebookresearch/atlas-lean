/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentEnrichedCompositionComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.HomObjectRelabelling

/-!
# Original closed operations through actual parameter and Hom replacement maps

These maps are built from the original functor's unit/product comparison,
the original closed operations, and supplied actual object isomorphisms.
Their full comparison laws are proved; preservation of identity or
composition and invertibility of the closed mate are not hypotheses.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesFiniteProducts F]

/-- The original whole Hom comparison retains its actual replacement inverse and both parameter maps. -/
def replacementHomComparison (A X : C) {A' X' H : D} (a : F.obj A ≅ A') (x : F.obj X ≅ X')
    (r : F.obj ((ihom A).obj X) ≅ H) : H ⟶ (ihom A').obj X' :=
  r.inv ≫ (comparison F A).app X ≫ (pre a.inv).app (F.obj X) ≫ (ihom A').map x.hom

/-- Identity uses the literal original closed identity followed by the actual Hom replacement. -/
def replacementIdentity (A : C) {H : D} (r : F.obj ((ihom A).obj A) ≅ H) : 𝟙_ D ⟶ H :=
  inv (terminalComparison F) ≫ F.map (MonoidalClosed.id A) ≫ r.hom

/-- Composition uses the two literal replacement inverses, original product comparison, and original composition. -/
def replacementComposition (A B X : C) {HAB HBX HAX : D}
    (rAB : F.obj ((ihom A).obj B) ≅ HAB) (rBX : F.obj ((ihom B).obj X) ≅ HBX)
    (rAX : F.obj ((ihom A).obj X) ≅ HAX) : HAB ⊗ HBX ⟶ HAX :=
  (rAB.inv ⊗ₘ rBX.inv) ≫ inv (prodComparison F ((ihom A).obj B) ((ihom B).obj X)) ≫
    F.map (MonoidalClosed.comp A B X) ≫ rAX.hom

/-- The full original identity becomes the actual closed identity at the changed parameter. -/
@[reassoc] theorem replacementIdentity_comparison (A : C) {A' H : D} (a : F.obj A ≅ A')
    (r : F.obj ((ihom A).obj A) ≅ H) :
    replacementIdentity F A r ≫ replacementHomComparison F A A a a r = MonoidalClosed.id A' := by
  simp only [replacementIdentity, replacementHomComparison, Category.assoc]
  rw [r.hom_inv_id_assoc, comparison_identity_assoc, MonoidalClosed.identity_isoConjugate]

/-- The entire original composition retains all three replacement maps and cancels the genuine middle parameter. -/
@[reassoc] theorem replacementComposition_comparison (A B X : C) {A' B' X' HAB HBX HAX : D}
    (a : F.obj A ≅ A') (b : F.obj B ≅ B') (x : F.obj X ≅ X')
    (rAB : F.obj ((ihom A).obj B) ≅ HAB) (rBX : F.obj ((ihom B).obj X) ≅ HBX)
    (rAX : F.obj ((ihom A).obj X) ≅ HAX) :
    replacementComposition F A B X rAB rBX rAX ≫ replacementHomComparison F A X a x rAX =
      (replacementHomComparison F A B a b rAB ⊗ₘ replacementHomComparison F B X b x rBX) ≫
        MonoidalClosed.comp A' B' X' := by
  simp only [replacementComposition, replacementHomComparison, Category.assoc]
  rw [rAX.hom_inv_id_assoc, comparison_enrichedComposition_assoc, MonoidalClosed.composition_isoConjugate a b x]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end CategoryTheory.MonoidalClosedComparison
