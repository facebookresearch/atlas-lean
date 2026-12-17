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
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FaithfulExactTargetDimension

/-!
# Detecting cohomological dimension on underlying abelian groups

The forgetful functor from modules over a ring to abelian groups is additive,
exact, and faithful. Thus ordinary right-derived cohomology with values in modules
has the same support and cohomological dimension after forgetting scalars. The
canonical comparison preserves the underlying degree-zero unit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uR uM

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {R : Type uR} [Ring R] (F : C ⥤ ModuleCat.{uM} R) [F.Additive]

/-- Vanishing in any degree can be tested on the derived functor obtained by
forgetting the module structure before right derivation. -/
theorem rightDerived_isZero_obj_iff_forget₂ (n : ℕ) (X : C) :
    IsZero ((F.rightDerived n).obj X) ↔
      IsZero (((F ⋙ forget₂ (ModuleCat.{uM} R) AddCommGrpCat.{uM}).rightDerived n).obj X) :=
  (rightDerived_isZero_obj_postcomposition_iff F
    (forget₂ (ModuleCat.{uM} R) AddCommGrpCat.{uM}) n X).symm

/-- A uniform cohomological upper bound for a module-valued additive functor is
equivalent to the same bound after forgetting scalars. -/
theorem rightDerived_vanishesAbove_iff_forget₂ (d : ℕ) :
    FunctorFamily.VanishesAbove F.rightDerived d ↔
      FunctorFamily.VanishesAbove
        (F ⋙ forget₂ (ModuleCat.{uM} R) AddCommGrpCat.{uM}).rightDerived d :=
  (rightDerived_vanishesAbove_postcomposition_iff F
    (forget₂ (ModuleCat.{uM} R) AddCommGrpCat.{uM}) d).symm

/-- Forgetting scalars before right derivation preserves the upper bound and a
nonzero witness in its top degree, hence preserves cohomological dimension. -/
theorem rightDerived_hasDimension_iff_forget₂ (d : ℕ) :
    FunctorFamily.HasDimension F.rightDerived d ↔
      FunctorFamily.HasDimension
        (F ⋙ forget₂ (ModuleCat.{uM} R) AddCommGrpCat.{uM}).rightDerived d :=
  (rightDerived_hasDimension_postcomposition_iff F
    (forget₂ (ModuleCat.{uM} R) AddCommGrpCat.{uM}) d).symm

end CategoryTheory.Functor
