/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitFromApproximant
public import MathlibExt.CategoryTheory.Monoidal.PushoutProductInitial
public import MathlibExt.CategoryTheory.MorphismProperty.PushoutProductConditions

/-!
# Right tensoring a trivial cofibration by a cofibrant object

The trivial-cofibration-by-cofibration pushout-product law gives the right-tensoring
condition for the unit approximant when the objects `Y ⊗ ⊥` are initial.
-/

@[expose] public section

set_option autoImplicit false

universe v u

open CategoryTheory Limits MonoidalCategory MorphismProperty
open scoped MonoidalCategory

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [ModelCategory C]

/-- If the pushout-product of a trivial cofibration with a cofibration is a trivial
cofibration and `Y ⊗ ⊥_ C` is initial for every `Y`, then `WhiskerRightTrivialCofibrationWeak C`
holds: right tensoring by any cofibrant object sends trivial cofibrations with cofibrant
source to weak equivalences. -/
theorem whiskerRightTrivialCofibrationWeak_of_pushoutProduct
    (hLaw : PushoutProductLe (trivialCofibrations C) (cofibrations C) (trivialCofibrations C))
    (hInit : ∀ Y : C, IsInitial (Y ⊗ ⊥_ C)) : WhiskerRightTrivialCofibrationWeak C := by
  intro X hX A B j _ hj
  have hi : cofibrations C (initial.to X) := (cofibration_iff _).mp hX
  have hCorner := hLaw j (initial.to X) hj hi
  exact (((trivialCofibrations C).arrow_mk_iso_iff
    (MonoidalCategory.Arrow.PushoutProduct.isInitialRightIsoOfTensor
      (Arrow.mk j) initialIsInitial (K := X) (hInit A) (hInit B))).mp hCorner).2

end HomotopicalAlgebra
