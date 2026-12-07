/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.PartialTotalSecondPageVerticalHomology

/-!
# Native second-page quotient and signed-row clients

The zero-column representative reaches the actual second page through
the original restriction and page-transition maps. Its E₂ coordinate
is the native degree-zero homology quotient. Negative integer rows
retain the native tensor sign and the original normalization map.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

section NaturalRows

variable (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (q : ℕ)

local notation "χ" => B.partialTotalFirstPageChoice

/-- The constructed page-two coordinate sends the shared representative
to the actual quotient of the vertical-homology complex. -/
example :
    (χ.componentIso q 0).inv ≫
        (χ.rowRestriction q).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ (χ.rowRestriction q)).inv ≫
        (χ.restrictionHomologyIso (χ.restrictionIndex 0 q)).hom ≫
        (χ.pageOneTwoIso 0 q).hom ≫
        (χ.secondPageVerticalHomologyIso 0 q).hom =
      (B.verticalHomologyComplex q).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ (B.verticalHomologyComplex q)).inv := by
  have h := congrArg
    (fun f => f ≫ (χ.secondPageVerticalHomologyIso 0 q).hom)
    (χ.secondPageVerticalHomologyIso_inv_representation_zero q).symm
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

end NaturalRows

section IntegerRows

variable (B : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (p p' : ℤ)

/-- Normalization in vertical degree `-1` intertwines the actual
differential with its negative native tensor sign. -/
example :
    (B.signedVerticalHomologyComplexIso (-1)).hom.f p ≫
        HomologicalComplex.homologyMap (B.d p p') (-1) =
      ((-1 : ℤˣ) • HomologicalComplex.homologyMap (B.d p p') (-1)) ≫
        (B.signedVerticalHomologyComplexIso (-1)).hom.f p' := by
  have h := (B.signedVerticalHomologyComplexIso (-1)).hom.comm p p'
  change
    (B.signedVerticalHomologyComplexIso (-1)).hom.f p ≫
        HomologicalComplex.homologyMap (B.d p p') (-1) =
      ((-1 : ℤ).negOnePow • HomologicalComplex.homologyMap (B.d p p') (-1)) ≫
        (B.signedVerticalHomologyComplexIso (-1)).hom.f p' at h
  simpa only [Int.negOnePow_neg, Int.negOnePow_one] using h

end IntegerRows

end

