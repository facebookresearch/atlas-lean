/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedPlusResolutionCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
import Mathlib.Tactic

/-!
# Ordinary coefficient compatibility of the actual derived singleton

The original ordinary and bounded-below derived comparisons use the same
extended injective resolution. Their coefficient squares identify the
native bounded-below coefficient map on an original singleton with the
native ordinary right-derived coefficient transformation in every degree.
The singleton comparison is the existing original comparison, not a new
chosen isomorphism.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The original derived singleton reader sends the actual bounded-below
coefficient transformation to the native ordinary right-derived map. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleIso_coefficient_app (X : C) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
        (G.rightDerivedFunctorPlusSingleIso n).hom.app X =
      (F.rightDerivedFunctorPlusSingleIso n).hom.app X ≫
        (NatTrans.rightDerived α n).app X := by
  change
    (RightDerivedFunctorPlusSingle.singleDerivedHomologyCoefficient α (n : ℤ)).app X ≫
        ((RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes G (n : ℤ)).hom.app X ≫
          (RightDerivedFunctorPlusSingle.rightDerivedIsoRes G n).inv.app X) =
      ((RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes F (n : ℤ)).hom.app X ≫
        (RightDerivedFunctorPlusSingle.rightDerivedIsoRes F n).inv.app X) ≫
          (NatTrans.rightDerived α n).app X
  calc
    (RightDerivedFunctorPlusSingle.singleDerivedHomologyCoefficient α (n : ℤ)).app X ≫
        ((RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes G (n : ℤ)).hom.app X ≫
          (RightDerivedFunctorPlusSingle.rightDerivedIsoRes G n).inv.app X) =
      ((RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes F (n : ℤ)).hom.app X ≫
        (RightDerivedFunctorPlusSingle.resolutionHomologyCoefficient α (n : ℤ)).app X) ≫
          (RightDerivedFunctorPlusSingle.rightDerivedIsoRes G n).inv.app X := by
            rw [← Category.assoc, RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes_coefficient_app]
    _ = (RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes F (n : ℤ)).hom.app X ≫
        ((RightDerivedFunctorPlusSingle.rightDerivedIsoRes F n).inv.app X ≫
          (NatTrans.rightDerived α n).app X) := by
            rw [Category.assoc, ← RightDerivedFunctorPlusSingle.rightDerivedIsoRes_inv_coefficient_app]
    _ = ((RightDerivedFunctorPlusSingle.rightDerivedPlusIsoRes F (n : ℤ)).hom.app X ≫
        (RightDerivedFunctorPlusSingle.rightDerivedIsoRes F n).inv.app X) ≫
          (NatTrans.rightDerived α n).app X := (Category.assoc _ _ _).symm

/-- The original singleton reader is natural in coefficient
transformations at the functor level, with the native ordinary map. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleIso_coefficient (n : ℕ) :
    Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor C 0)
        (Functor.whiskerRight α.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D (n : ℤ))) ≫
        (G.rightDerivedFunctorPlusSingleIso n).hom =
      (F.rightDerivedFunctorPlusSingleIso n).hom ≫ NatTrans.rightDerived α n := by
  apply NatTrans.ext
  funext X
  exact rightDerivedFunctorPlusSingleIso_coefficient_app α X n

/-- The inverse original singleton reader preserves the same actual
native ordinary coefficient transformation. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleIso_inv_coefficient_app (X : C) (n : ℕ) :
    (F.rightDerivedFunctorPlusSingleIso n).inv.app X ≫ (NatTrans.rightDerived α n).app X =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
        (G.rightDerivedFunctorPlusSingleIso n).inv.app X := by
  apply (cancel_mono ((G.rightDerivedFunctorPlusSingleIso n).hom.app X)).1
  simp only [Category.assoc, rightDerivedFunctorPlusSingleIso_coefficient_app,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor
