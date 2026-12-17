/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactTargetCoefficientProperties
public import MathlibExtTest.CategoryTheory.Abelian.RightDerived.IntegerProductSwapDimension

/-!
# Detecting noninvertible doubling on a derived coefficient object

For the product-ring source equivalence and exact module forgetful functor,
the coefficient transformation given by doubling is not invertible on the
degree-zero derived source object. The exact target criterion detects this from
the original integer-product classes and their published noninvertible derived map.
-/

@[expose] public noncomputable section

open CategoryTheory
open MathlibExtTest.IntegerProductSwapDimension

namespace MathlibExtTest.ExactCoefficientDoubling

/-- Doubling on the exact faithful coefficient forgetful functor. -/
abbrev twiceUnderlying : underlying ⟶ underlying := 2 • 𝟙 underlying

/-- Pulling coefficient doubling along the source equivalence gives the
original doubling transformation on the received functor. -/
theorem whiskerLeft_twiceUnderlying :
    whiskerLeft (sourceChange ⋙ coefficient) twiceUnderlying = twiceReceived := by
  ext X
  rfl

/-- Doubling is not invertible on the actual degree-zero derived source object,
as detected by the canonical exact target coefficient criterion. -/
theorem not_isIso_twiceUnderlying_on_derived_source :
    ¬ IsIso (twiceUnderlying.app (((sourceChange ⋙ coefficient).rightDerived 0).obj regular)) := by
  intro h
  have hd := (Functor.rightDerived_postcomposition_isIso_iff
    (sourceChange ⋙ coefficient) underlying underlying twiceUnderlying 0 regular).mpr h
  rw [whiskerLeft_twiceUnderlying] at hd
  exact not_isIso_rightDerived_twice hd

end MathlibExtTest.ExactCoefficientDoubling
