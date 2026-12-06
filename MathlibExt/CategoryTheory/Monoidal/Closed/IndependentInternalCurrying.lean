/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentProductComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingEvaluation

/-!
# Full internal currying through the canonical product comparison

Both inverse transposes and the original associator identify the entire
internal currying isomorphism. The product comparison is the canonical one
of the actual finite product preserving functor. The proof generalizes
the canonical Source's first-JT calculation to independent Hom universes.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]

/-- The full internal currying isomorphism commutes with the same actual closed comparison. -/
theorem comparison_currying (F : C ⥤ D) [Limits.PreservesFiniteProducts F] (A B X : C) :
    (comparison F (A ⊗ B)).app X ≫ (pre (inv (prodComparison F A B))).app (F.obj X) ≫
        (ihomCurryIso (F.obj A) (F.obj B) (F.obj X)).hom =
      F.map ((ihomCurryIso A B X).hom) ≫ (comparison F B).app ((ihom A).obj X) ≫
        (ihom (F.obj B)).map ((comparison F A).app X) := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  have hμ (Y Z : C) : Functor.LaxMonoidal.μ F Y Z = inv (prodComparison F Y Z) := by
    rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
    apply IsIso.eq_inv_of_hom_inv_id
    rw [← prodComparisonIso_hom]
    exact Iso.hom_inv_id _
  apply uncurry_injective
  apply uncurry_injective
  rw [← Category.assoc, uncurry_currying_comp, uncurry_pre_app, comparison_uncurry]
  change (α_ (F.obj A) (F.obj B) (F.obj ((ihom (A ⊗ B)).obj X))).inv ≫
      inv (prodComparison F A B) ▷ F.obj ((ihom (A ⊗ B)).obj X) ≫
        inv (prodComparison F (A ⊗ B) ((ihom (A ⊗ B)).obj X)) ≫
          F.map ((ihom.ev (A ⊗ B)).app X) =
    uncurry (uncurry (F.map (curry (curry
      ((α_ A B ((ihom (A ⊗ B)).obj X)).inv ≫ (ihom.ev (A ⊗ B)).app X))) ≫
        (comparison F B).app ((ihom A).obj X) ≫
          (ihom (F.obj B)).map ((comparison F A).app X)))
  have hB := comparison_curry F B ((ihom (A ⊗ B)).obj X) ((ihom A).obj X)
    (curry ((α_ A B ((ihom (A ⊗ B)).obj X)).inv ≫ (ihom.ev (A ⊗ B)).app X))
  have hA := comparison_curry F A (B ⊗ (ihom (A ⊗ B)).obj X) X
    ((α_ A B ((ihom (A ⊗ B)).obj X)).inv ≫ (ihom.ev (A ⊗ B)).app X)
  conv_rhs =>
    rw [← Category.assoc, hB, ← curry_natural_right, uncurry_curry,
      Category.assoc, uncurry_natural_left, hA, uncurry_curry]
  simp only [← hμ, F.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc]

end CategoryTheory.MonoidalClosedComparison
