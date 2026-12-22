/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentProductComparison

/-!
# The same closed comparison is invertible under an actual equivalence

An actual adjunction, full faithfulness of its right adjoint, and preservation
of the original product diagrams by its left adjoint imply invertibility of
the canonical closed comparison. The Frobenius map retains the actual
adjunction counit. This is the independent Hom universe extension of the
Frobenius argument in Mathlib's `Monoidal.Closed.Functor`, not an assumption
that evaluation or currying is preserved.
-/

noncomputable section
universe uC vC uD vD
open CategoryTheory Category MonoidalCategory MonoidalClosed CartesianMonoidalCategory TwoSquare
open scoped MonoidalCategory

namespace CategoryTheory.MonoidalClosedComparison

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D]
  {F : C ⥤ D} {L : D ⥤ C}

/-- The actual counit follows the canonical left product comparison. -/
def frobenius (adj : L ⊣ F) (A : C) :
    tensorLeft (F.obj A) ⋙ L ⟶ L ⋙ tensorLeft A :=
  prodComparisonNatTrans L (F.obj A) ≫
    Functor.whiskerLeft L ((tensoringLeft C).map (adj.counit.app A))

/-- Both whole original product coordinates and the actual counit are retained. -/
theorem frobenius_app (adj : L ⊣ F) (A : C) (B : D) :
    (frobenius adj A).app B =
      prodComparison L (F.obj A) B ≫ adj.counit.app A ▷ L.obj B := rfl

/-- Product preservation and the genuine fully faithful adjunction make this map invertible. -/
instance frobenius_isIso (adj : L ⊣ F) (A : C)
    [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) L] [F.Full] [F.Faithful] :
    IsIso (frobenius adj A) := by
  have : ∀ B, IsIso ((frobenius adj A).app B) := by
    intro B
    rw [frobenius_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable [MonoidalClosed C] [MonoidalClosed D]
  [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) F]

set_option backward.defeqAttrib.useBackward true in
/-- The actual Frobenius map has exactly the canonical closed comparison as its conjugate mate. -/
theorem frobenius_mate (adj : L ⊣ F) (A : C) :
    conjugateEquiv (adj.comp (ihom.adjunction A)) ((ihom.adjunction (F.obj A)).comp adj)
        (frobenius adj A) = comparison F A := by
  unfold comparison frobenius
  have conjeq := iterated_mateEquiv_conjugateEquiv adj adj
    (ihom.adjunction (F.obj A)) (ihom.adjunction A)
    (prodComparisonNatTrans L (F.obj A) ≫
      Functor.whiskerLeft L ((tensoringLeft C).map (adj.counit.app A)))
  rw [← conjeq]
  congr 1
  ext B
  unfold mateEquiv
  simp only [Functor.comp_obj, curriedTensor_obj_obj, Equiv.coe_fn_mk, Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp, Category.assoc, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, prodComparisonNatTrans_app, curriedTensor_map_app,
    Functor.comp_map, curriedTensor_obj_map, Functor.leftUnitor_hom_app,
    Category.comp_id, Category.id_comp, prodComparisonNatIso_inv, NatIso.isIso_inv_app]
  rw [← F.map_comp, ← F.map_comp]
  simp only [Functor.map_comp]
  apply IsIso.eq_inv_of_inv_hom_id
  simp only [Category.assoc]
  rw [prodComparison_natural_whiskerLeft, prodComparison_natural_whiskerRight_assoc]
  slice_lhs 2 3 => rw [← prodComparison_comp]
  simp only [Category.assoc]
  unfold prodComparison
  simp

/-- Invertibility is proved from the actual adjunction and product diagrams. -/
theorem comparison_isIso (adj : L ⊣ F) (A : C)
    [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) L] [F.Full] [F.Faithful] :
    IsIso (comparison F A) := by
  rw [← frobenius_mate adj A]
  infer_instance

/-- An actual Cartesian equivalence gives an isomorphism with the original canonical mate as its forward map. -/
def equivalenceComparisonIso (e : C ≌ D) (A B : C) :
    e.functor.obj ((ihom A).obj B) ≅ (ihom (e.functor.obj A)).obj (e.functor.obj B) := by
  letI : IsIso (comparison e.functor A) := comparison_isIso e.symm.toAdjunction A
  exact asIso ((comparison e.functor A).app B)

/-- The forward comparison map is not replaced by a separately selected isomorphism. -/
theorem equivalenceComparisonIso_hom (e : C ≌ D) (A B : C) :
    (equivalenceComparisonIso e A B).hom = (comparison e.functor A).app B := rfl

omit [MonoidalClosed C] [MonoidalClosed D] in
/-- The inverse equivalence uses its actual unit as the Frobenius counit. -/
theorem equivalence_frobenius (e : C ≌ D) (A : C) (B : D) :
    (frobenius e.symm.toAdjunction A).app B =
      prodComparison e.inverse (e.functor.obj A) B ≫ e.unitIso.inv.app A ▷ e.inverse.obj B := rfl

end CategoryTheory.MonoidalClosedComparison
