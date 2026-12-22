/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentEnrichedCompositionComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.ComparisonEvaluationIsos
import MathlibExt.CategoryTheory.Monoidal.Closed.CompositionParameterIsos

/-!
# Whole composition through the actual canonical mate and parameter isomorphisms

The original whole composition, actual inverse product comparison and
literal middle bridge determine the transported composition square. The
two categories and their Hom universes are independent. The hypotheses
are equations of the original supplied maps, which native clients prove
from their actual composition and replacement maps.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison
variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesFiniteProducts F]

/-- The actual inverse product and canonical mate preserve the whole original composition with its middle map. -/
theorem comparison_compositionWithMiddle (A B P X H₁ H₂ H₃ : C)
    (j₁ : H₁ ⟶ (ihom A).obj B) (j₂ : H₂ ⟶ (ihom P).obj X) (j₃ : H₃ ⟶ (ihom A).obj X)
    (m : B ⟶ P) (c : H₁ ⊗ H₂ ⟶ H₃)
    (hc : c ≫ j₃ = (j₁ ⊗ₘ (j₂ ≫ (pre m).app X)) ≫ MonoidalClosed.comp A B X) :
    inv (prodComparison F H₁ H₂) ≫ F.map c ≫ F.map j₃ ≫ (comparison F A).app X =
      ((F.map j₁ ≫ (comparison F A).app B) ⊗ₘ
        (F.map j₂ ≫ (comparison F P).app X ≫ (pre (F.map m)).app (F.obj X))) ≫
          MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj X) := by
  rw [← F.map_comp_assoc, hc, F.map_comp, Category.assoc,
    prodComparison_inv_natural_assoc, comparison_enrichedComposition,
    tensorHom_comp_tensorHom_assoc, F.map_comp, Category.assoc, ← comparison_source]

/-- The SAME canonical comparison retains all three represented-object legs and the actual mixed middle triangle. -/
theorem comparisonAfterIsos_composition (A B P X H₁ H₂ H₃ : C)
    (A' B' X' H₁' H₂' H₃' : D)
    (a : F.obj A ≅ A') (b : F.obj B ≅ B') (p : F.obj P ≅ B') (x : F.obj X ≅ X')
    (h₁ : F.obj H₁ ≅ H₁') (h₂ : F.obj H₂ ≅ H₂') (h₃ : F.obj H₃ ≅ H₃')
    (j₁ : H₁ ⟶ (ihom A).obj B) (j₂ : H₂ ⟶ (ihom P).obj X) (j₃ : H₃ ⟶ (ihom A).obj X)
    (m : B ⟶ P) (c : H₁ ⊗ H₂ ⟶ H₃)
    (hc : c ≫ j₃ = (j₁ ⊗ₘ (j₂ ≫ (pre m).app X)) ≫ MonoidalClosed.comp A B X)
    (hm : F.map m = b.hom ≫ p.inv) :
    ((h₁.inv ⊗ₘ h₂.inv) ≫ inv (prodComparison F H₁ H₂) ≫ F.map c ≫ h₃.hom) ≫
        comparisonAfterIsos F A X H₃ A' X' H₃' a x h₃ j₃ =
      (comparisonAfterIsos F A B H₁ A' B' H₁' a b h₁ j₁ ⊗ₘ
        comparisonAfterIsos F P X H₂ B' X' H₂' p x h₂ j₂) ≫ MonoidalClosed.comp A' B' X' := by
  let d₁ := (pre a.inv).app (F.obj B) ≫ (ihom A').map b.hom
  let d₂ := (pre p.inv).app (F.obj X) ≫ (ihom B').map x.hom
  let d₃ := (pre a.inv).app (F.obj X) ≫ (ihom A').map x.hom
  let f₁ := h₁.inv ≫ F.map j₁ ≫ (comparison F A).app B
  let f₂ := h₂.inv ≫ F.map j₂ ≫ (comparison F P).app X
  have hbase := comparison_compositionWithMiddle F A B P X H₁ H₂ H₃ j₁ j₂ j₃ m c hc
  calc
    _ = (h₁.inv ⊗ₘ h₂.inv) ≫
        (inv (prodComparison F H₁ H₂) ≫ F.map c ≫ F.map j₃ ≫ (comparison F A).app X) ≫ d₃ := by
      simp only [comparisonAfterIsos, d₃, Category.assoc, Iso.hom_inv_id_assoc]
    _ = (h₁.inv ⊗ₘ h₂.inv) ≫
        (((F.map j₁ ≫ (comparison F A).app B) ⊗ₘ
          (F.map j₂ ≫ (comparison F P).app X ≫ (pre (F.map m)).app (F.obj X))) ≫
            MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj X)) ≫ d₃ :=
      congrArg (fun k => (h₁.inv ⊗ₘ h₂.inv) ≫ k ≫ d₃) hbase
    _ = (f₁ ⊗ₘ f₂) ≫ (ihom (F.obj A)).obj (F.obj B) ◁
        (pre (b.hom ≫ p.inv)).app (F.obj X) ≫
          MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj X) ≫ d₃ := by
      rw [hm]
      have ht := tensorHom_comp_whiskerLeft f₁ f₂ ((pre (b.hom ≫ p.inv)).app (F.obj X))
      simpa only [f₁, f₂, Functor.comp_obj, Category.assoc, tensorHom_comp_tensorHom_assoc] using
        congrArg (fun k => k ≫ MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj X) ≫ d₃) ht.symm
    _ = (f₁ ⊗ₘ f₂) ≫ (d₁ ⊗ₘ d₂) ≫ MonoidalClosed.comp A' B' X' := by
      rw [composition_mixedParameterIsos (F.obj A) (F.obj B) (F.obj P) (F.obj X)
        A' B' X' a b p x]
    _ = _ := by
      simp only [f₁, f₂, d₁, d₂, comparisonAfterIsos, tensorHom_comp_tensorHom_assoc, Category.assoc]

end CategoryTheory.MonoidalClosedComparison
