/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalLocalizedComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModelComparison

/-!
# Left-derived computation of the universal bounded total comparison

Applying the left-derived functor to the actual localized augmentation
comparison agrees with comparison of the termwise mapped CE totals through
the native counit. Total projectivity is earned from the recorded CE fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC wC uD vD wD

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughProjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {A : ChainComplex C ℤ}
  [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
  (F : C ⥤ D) [F.Additive]

/-- The left-derived image of the localized comparison commutes with the
actual native counit maps to the two mapped total models. Both original bounds
are supplied independently; no computation isomorphism is an input. -/
@[reassoc]
theorem localizedTotalComparisonIso_leftDerivedFunctorMinus
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    F.leftDerivedFunctorMinus.map
        (localizedTotalComparisonIso P Q bP bQ hP hQ).hom ≫
        F.leftDerivedFunctorMinusCounit.app (Q.totalCochainMinus bQ hQ) =
      F.leftDerivedFunctorMinusCounit.app (P.totalCochainMinus bP hP) ≫
        (mappedTotalModelComparisonIso F P Q bP hP).hom := by
  letI : ∀ n : ℤ, Projective ((P.totalCochainMinus bP hP).obj.X n) :=
    P.projective_totalCochainMinus_X bP hP
  letI : ∀ n : ℤ, Projective ((Q.totalCochainMinus bQ hQ).obj.X n) :=
    Q.projective_totalCochainMinus_X bQ hQ
  let L := F.leftDerivedFunctorMinus
  let X := (DerivedCategory.Minus.Q C).obj (originalCochainMinus A bP hP)
  let eP : (DerivedCategory.Minus.Q C).obj (P.totalCochainMinus bP hP) ≅ X :=
    P.localizedTotalAugmentationIso bP hP
  let eQ : (DerivedCategory.Minus.Q C).obj (Q.totalCochainMinus bQ hQ) ≅ X :=
    Q.localizedTotalAugmentationIso bQ hQ
  let cP := F.leftDerivedFunctorMinusObjIso (P.totalCochainMinus bP hP)
  let cQ := F.leftDerivedFunctorMinusObjIso (Q.totalCochainMinus bQ hQ)
  change L.map (eP.hom ≫ eQ.inv) ≫ cQ.hom =
    cP.hom ≫ ((cP.inv ≫ L.map eP.hom) ≫ (L.map eQ.inv ≫ cQ.hom))
  rw [Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end CategoryTheory.CartanEilenbergResolutionInt
