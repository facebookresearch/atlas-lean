/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeFirstPageRow
public import MathlibExt.Algebra.Homology.CochainSignedHomologyRow
import Mathlib.Tactic

/-! # The actual native second page from recorded split homology resolutions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace HomologicalComplex₂

section OriginalRow

variable {D : Type*} [Category* D] [Abelian D]
  (M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original natural column-homology row is the native signed row, through the
native integer-unit change of row coordinates. -/
def productTotalOriginalNatRowSignedIso (q : ℤ) :
    (productTotalOriginalColumnHomologyRow M q).restriction ComplexShape.embeddingUpNat ≅
      signedCochainHomologyRow M q := by
  let e := (ComplexShape.embeddingDownNatToInt.restrictionFunctor Dᵒᵖ).mapIso
    (signedVerticalHomologyComplexIso M.flip q)
  simpa only [productTotalOriginalColumnHomologyRow, signedCochainHomologyRow] using
    (HomologicalComplex.unopFunctor D (.down ℕ)).mapIso e.op

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- The actual native second page reads the original native signed homology row. -/
def productTotalNativeSecondPageSignedRowHomologyIso (p : ℕ) (q : ℤ) :
    ((productTotalNativeIntegerSpectralSequence M hneg).page 2).X ((p : ℤ), q) ≅
      (signedCochainHomologyRow M q).homology p :=
  productTotalNativeSecondPageOriginalNatRowHomologyIso M hneg p q ≪≫
    (homologyFunctor D (.up ℕ) p).mapIso (productTotalOriginalNatRowSignedIso M q)

end OriginalRow

section Coefficients

universe u v uD vD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (Γ : C ⥤ D) [Γ.Additive]

local notation "M" => (((Γ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex
  (.down ℤ)).obj P)

/-- Additive coefficients retain the original negative-resolution zero objects. -/
theorem productTotalMappedNegativeResolution_zero
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r)) :
    ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r) := by
  intro i r hr
  have h : 𝟙 ((P.X i).X r) = 0 := (IsZero.iff_id_eq_zero _).1 (hneg i r hr)
  rw [IsZero.iff_id_eq_zero]
  simpa using congrArg (fun f => Γ.op.map f) h

variable [M.HasTotal (.down ℤ)]

/-- The actual native product-tail second page is `RᵖΓ(Hᑫ A)`, using the original
split rows and the recorded projective resolution of `A.op.homology q`. Both integer
cochain directions and the original product total are retained. -/
def productTotalNativeSplitRowSecondPageIso
    (A : CochainComplex C ℤ) (q : ℤ)
    (s : ∀ r : ℤ, Splitting (P.flip.X r))
    (R : ProjectiveResolution (A.op.homology q))
    (hR : R.complex =
      (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj
        (P.flip.verticalHomologyComplexOfShapes q))
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r)) (p : ℕ) :
    ((productTotalNativeIntegerSpectralSequence M
      (productTotalMappedNegativeResolution_zero P Γ hneg)).page 2).X ((p : ℤ), q) ≅
        (Γ.rightDerived p).obj (A.homology q) :=
  productTotalNativeSecondPageSignedRowHomologyIso M
      (productTotalMappedNegativeResolution_zero P Γ hneg) p q ≪≫
    signedCochainHomologyRowRightDerivedIso P Γ A q s R hR p

end Coefficients

end HomologicalComplex₂
