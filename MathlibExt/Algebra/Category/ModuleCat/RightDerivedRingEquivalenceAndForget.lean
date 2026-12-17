/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SourceEquivalenceDimension

/-!
# Cohomological dimension after a ring isomorphism and forgetting scalars

Restriction along a ring isomorphism is an additive equivalence of module
categories. Combining it with the exact faithful forgetful functor on coefficient
modules preserves every ordinary right-derived upper bound and exact dimension.
The two canonical comparisons also preserve the original degree-zero unit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR uS uT uM uN

namespace CategoryTheory.Functor

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
  [HasInjectiveResolutions (ModuleCat.{uM} R)]
  [HasInjectiveResolutions (ModuleCat.{uM} S)]
  (e : R ≃+* S) (F : ModuleCat.{uM} R ⥤ ModuleCat.{uN} T) [F.Additive]

/-- A uniform upper bound for a module-valued additive functor can be checked
after restricting its source along a ring isomorphism and forgetting coefficient scalars. -/
theorem rightDerived_vanishesAbove_ringEquiv_forget₂_iff (d : ℕ) :
    FunctorFamily.VanishesAbove
        ((ModuleCat.restrictScalars e.toRingHom ⋙ F) ⋙
          forget₂ (ModuleCat.{uN} T) AddCommGrpCat.{uN}).rightDerived d ↔
      FunctorFamily.VanishesAbove F.rightDerived d :=
  rightDerived_vanishesAbove_pre_postcomposition_iff
    (ModuleCat.restrictScalars e.toRingHom) F (forget₂ _ _) d

/-- Restricting the source along a ring isomorphism and forgetting coefficient
scalars preserves exact cohomological dimension, including its nonzero witness. -/
theorem rightDerived_hasDimension_ringEquiv_forget₂_iff (d : ℕ) :
    FunctorFamily.HasDimension
        ((ModuleCat.restrictScalars e.toRingHom ⋙ F) ⋙
          forget₂ (ModuleCat.{uN} T) AddCommGrpCat.{uN}).rightDerived d ↔
      FunctorFamily.HasDimension F.rightDerived d :=
  rightDerived_hasDimension_pre_postcomposition_iff
    (ModuleCat.restrictScalars e.toRingHom) F (forget₂ _ _) d

end CategoryTheory.Functor
