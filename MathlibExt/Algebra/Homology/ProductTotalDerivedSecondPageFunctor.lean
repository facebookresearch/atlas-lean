/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalDerivedSecondPageCoefficient
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientFunctoriality

/-!
# The canonical ordinary E2 reader as a natural isomorphism of graded-family diagrams

The actual native second-page families of an additive coefficient diagram
are naturally isomorphic to the ordinary derived object-family diagram.
Components use the constructed signed phase and recorded-row resolution
reader; naturality is the proved actual coefficient square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open HomologicalComplex₂.ResolutionProductTailCoefficient

universe u v uD vD uJ vJ

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (X : GradedObject ℤ C)

local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Cᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Cᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))

variable (R : ∀ q : ℤ, ProjectiveResolution (op (X q)))
  (hR : ∀ q : ℤ, (R q).complex = (rowC q).obj P)
  (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r))
  {J : Type uJ} [Category.{vJ} J]
  (A : J ⥤ (C ⥤ D)) [∀ j, (A.obj j).Additive]
  [∀ j, (mapBicomplex (A.obj j).op P).HasTotal (.down ℤ)]

/-- The native page-two and ordinary derived families form the actual comparison NatIso. -/
def productTotalOrdinarySecondE2FamilyNatIso :
    coefficientSecondPageFamilyDiagram P A ≅ A.rightDerivedSecondFamilyDiagram X :=
  NatIso.ofComponents
    (fun j => productTotalOrdinarySecondE2FamilyIso P (A.obj j) X R hR s hneg)
    (fun f => productTotalOrdinarySecondE2FamilyIso_coefficient P X R hR s (A.map f) hneg)

/-- Each component retains the original all-integer canonical E2 reader. -/
theorem productTotalOrdinarySecondE2FamilyNatIso_hom_app (j : J) (p q : ℤ) :
    ((productTotalOrdinarySecondE2FamilyNatIso P X R hR s hneg A).hom.app j) (p, q) =
      (productTotalOrdinarySecondE2AllIntIso P (A.obj j) X R hR s hneg p q).hom := rfl

end HomologicalComplex₂
