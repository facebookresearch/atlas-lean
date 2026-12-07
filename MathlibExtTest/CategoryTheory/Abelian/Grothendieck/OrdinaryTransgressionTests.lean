/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.Grothendieck.FiveTerm

/-!
# The ordinary vertical edge and its same-sequence transgression

For the injective-to-acyclic composite construction, the vertical edge
lands in the kernel of this construction's actual page-two differential.
The displayed equation keeps the ordinary degree-zero axis comparisons.
-/

noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Grothendieck

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  (hFG : InjectivesAreOuterAcyclic F G) (X : A)

example :
    cartanEilenbergVerticalEdgeOne F G hFG X ≫
        (cartanEilenbergVerticalAxisIso F G X).inv ≫
        ((cartanEilenbergSpectralSequence F G X).page 2).d (0, 1) (2, 0) ≫
        (cartanEilenbergHorizontalAxisIso F G X 2).hom = 0 := by
  have h := (cartanEilenbergFiveTerm_exact F G hFG X).zero 1 (by decide)
  change cartanEilenbergVerticalEdgeOne F G hFG X ≫
    cartanEilenbergTransgression F G X = 0 at h
  simpa only [cartanEilenbergTransgression, Category.assoc] using h

end
