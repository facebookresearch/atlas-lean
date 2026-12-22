/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# The canonical closed comparison with independent Hom universes

The actual product comparison and the two product/Hom adjunctions determine
the comparison by taking its mate. Evaluation and currying are derived from
that construction. Object and Hom universes of the two categories are
independent. When the Hom universes agree this is exactly Mathlib's
`expComparison`, whose historical authorship remains in its original module.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) F]

/-- The comparison is the mate of the inverse canonical product comparison. -/
def comparison (A : C) : ihom A ⋙ F ⟶ F ⋙ ihom (F.obj A) :=
  mateEquiv (ihom.adjunction A) (ihom.adjunction (F.obj A)) (prodComparisonNatIso F A).inv

/-- The mate retains the actual two evaluation counits and the canonical product map. -/
@[reassoc] theorem comparison_evaluation (A B : C) :
    F.obj A ◁ ((comparison F A).app B) ≫ (ihom.ev (F.obj A)).app (F.obj B) =
      inv (prodComparison F A ((ihom A).obj B)) ≫ F.map ((ihom.ev A).app B) := by
  convert! mateEquiv_counit (ihom.adjunction A) (ihom.adjunction (F.obj A))
    (prodComparisonNatIso F A).inv B using 2
  apply IsIso.inv_eq_of_hom_inv_id
  simp only [prodComparisonNatTrans_app, prodComparisonNatIso_inv, NatIso.isIso_inv_app,
    IsIso.hom_inv_id]

/-- The actual two coevaluation units use the same inverse product comparison. -/
@[reassoc] theorem comparison_coevaluation (A B : C) :
    F.map ((ihom.coev A).app B) ≫ (comparison F A).app (A ⊗ B) =
      (ihom.coev (F.obj A)).app (F.obj B) ≫
        (ihom (F.obj A)).map (inv (prodComparison F A B)) := by
  convert! unit_mateEquiv (ihom.adjunction A) (ihom.adjunction (F.obj A))
    (prodComparisonNatIso F A).inv B using 3
  apply IsIso.inv_eq_of_hom_inv_id
  simp

/-- Uncurrying the canonical comparison recovers the original evaluation map. -/
theorem comparison_uncurry (A B : C) :
    uncurry ((comparison F A).app B) =
      inv (prodComparison F A ((ihom A).obj B)) ≫ F.map ((ihom.ev A).app B) := by
  rw [uncurry_eq, comparison_evaluation]

/-- Every actual transpose commutes with this same product and closed comparison. -/
theorem comparison_curry (A P B : C) (f : A ⊗ P ⟶ B) :
    F.map (curry f) ≫ (comparison F A).app B =
      curry (inv (prodComparison F A P) ≫ F.map f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, comparison_uncurry, uncurry_curry]
  rw [← Category.assoc, ← prodComparison_inv_natural_whiskerLeft, Category.assoc,
    ← F.map_comp, ← uncurry_eq, uncurry_curry]

/-- Every original target arrow acts through both full Hom functors. -/
@[reassoc] theorem comparison_target (A : C) {B B' : C} (g : B ⟶ B') :
    F.map ((ihom A).map g) ≫ (comparison F A).app B' =
      (comparison F A).app B ≫ (ihom (F.obj A)).map (F.map g) :=
  (comparison F A).naturality g

/-- Every original source arrow acts through both actual contravariant Hom actions. -/
@[reassoc] theorem comparison_source {A A' : C} (f : A' ⟶ A) (B : C) :
    (comparison F A).app B ≫ (pre (F.map f)).app (F.obj B) =
      F.map ((pre f).app B) ≫ (comparison F A').app B := by
  apply uncurry_injective
  rw [uncurry_pre_app, comparison_uncurry, uncurry_natural_left, comparison_uncurry]
  simp only [Functor.comp_obj]
  rw [← Category.assoc, ← prodComparison_inv_natural_whiskerRight F f, Category.assoc]
  rw [← prodComparison_inv_natural_whiskerLeft_assoc F ((pre f).app B),
    ← F.map_comp, ← F.map_comp, id_tensor_pre_app_comp_ev]

/-- Both original variables commute through the same single comparison square. -/
@[reassoc] theorem comparison_map {A A' B B' : C} (f : A' ⟶ A) (g : B ⟶ B') :
    F.map ((pre f).app B ≫ (ihom A').map g) ≫ (comparison F A').app B' =
      (comparison F A).app B ≫ (pre (F.map f)).app (F.obj B) ≫
        (ihom (F.obj A')).map (F.map g) := by
  rw [F.map_comp, Category.assoc, comparison_target, ← Category.assoc, ← comparison_source,
    Category.assoc]

end CategoryTheory.MonoidalClosedComparison
