/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailTranslatedComparison
public import MathlibExt.Algebra.Homology.ProductTotalFirstPagePhysicalRow

/-!
# The actual band reader of the native first-page cochain

The actual first-page model map, native literal interval and original
adjacent quotient give a computed finite-band chart. Its translated-column
homology comparison and native row label retain the same original maps as
the physical first-page reader. The final integer phase is p times q.

The resulting components are those of the constructed physical-row
cochain isomorphism. Hence they preserve the actual native D1 differential,
and the same cochain reader supplies the native successor homology map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.SpectralObject

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "S₁" => productTotalKernelSpectralSequence M hneg
local notation "R" q => M.dualResolutionHorizontalHomologyComplex q

/-- The actual native first-page object has its original adjacent finite-band chart. -/
def productTotalKernelFirstPageBandIso (p : ℕ) (q : ℤ) :
    (S₁.page 1).X ((p : ℤ), q) ≅
      (productTotalNativeBand M hneg p (p + 1)).homology (q + (p : ℤ)) :=
  (HomologicalComplex.eval C (.up ℤ) (p : ℤ)).mapIso
      (productTotalFirstPageRowModelIso M hneg q).symm ≪≫
    M.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
      coreE₁DecreasingCohomological ((p : ℤ), q)
      ((-((p : ℤ) + 1) : ℤ) : EInt) ((-(p : ℤ) : ℤ) : EInt)
      (by congr 1; omega) rfl (q + (p : ℤ)) (by omega) ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) (q + (p : ℤ))).mapIso
      (M.dualResolutionLiteralCutoffIntervalIsoLayer (p : ℤ) ≪≫
        (M.dualResolutionAdjacentQuotientIsoLayer (p : ℤ)).symm ≪≫
        productTotalOldAdjacentBandIso M hneg p)

/-- The adjacent finite-band chart retains the original translated row and sum degree. -/
def productTotalBandOriginalRowAtSumIso (p : ℕ) (q : ℤ) :
    (productTotalNativeBand M hneg p (p + 1)).homology (q + (p : ℤ)) ≅
      (productTotalOriginalColumn M p).homology q :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) (q + (p : ℤ))).mapIso
      (productTotalNativeBandTranslatedRowIso M hneg p) ≪≫
    M.dualResolutionTranslatedRowHomologyIso (p : ℤ) (q + (p : ℤ)) ≪≫
    eqToIso (congrArg (fun n => (productTotalOriginalColumn M p).homology n)
      (show q + (p : ℤ) - (p : ℤ) = q by omega))

private theorem productTotalInverseLayerBandTranslated_hom (p : ℕ) :
    (M.dualResolutionAdjacentQuotientIsoLayer (p : ℤ)).inv ≫
        (productTotalOldAdjacentBandIso M hneg p).hom ≫
        (productTotalNativeBandTranslatedRowIso M hneg p).hom =
      (M.dualResolutionLayerTranslatedRowIso (p : ℤ)).hom := by
  have h := congrArg Iso.hom (productTotalOldAdjacentTranslatedViaBandIso_eq M hneg p)
  simp only [productTotalOldAdjacentTranslatedViaBandIso,
    ResolutionProductTailCoefficient.quotientTranslatedIso, Iso.trans_hom] at h
  rw [h, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem productTotalInverseLayerBandTranslated_homology (p : ℕ) (n : ℤ) :
    HomologicalComplex.homologyMap
        (M.dualResolutionAdjacentQuotientIsoLayer (p : ℤ)).inv n ≫
      HomologicalComplex.homologyMap (productTotalOldAdjacentBandIso M hneg p).hom n ≫
      HomologicalComplex.homologyMap (productTotalNativeBandTranslatedRowIso M hneg p).hom n =
        HomologicalComplex.homologyMap
          (M.dualResolutionLayerTranslatedRowIso (p : ℤ)).hom n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (productTotalInverseLayerBandTranslated_hom M hneg p)

/-- The actual adjacent-band reader is the original literal first-page row reader. -/
@[reassoc]
theorem productTotalKernelFirstPageBand_originalRow (p : ℕ) (q : ℤ) :
    (productTotalKernelFirstPageBandIso M hneg p q).hom ≫
        (productTotalBandOriginalRowAtSumIso M hneg p q).hom =
      ((productTotalSpectralSequenceModelIso M hneg).inv.hom 1 le_rfl).f ((p : ℤ), q) ≫
        (M.dualResolutionTailE1LiteralSourceRowIso (p : ℤ) q).hom := by
  simp only [productTotalKernelFirstPageBandIso, productTotalBandOriginalRowAtSumIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, HomologicalComplex.eval_map,
    productTotalFirstPageRowModelIso_inv_f, HomologicalComplex.homologyMap_comp,
    Category.assoc, productTotalInverseLayerBandTranslated_homology_assoc,
    dualResolutionTailE1LiteralSourceRowIso, dualResolutionLayerRowHomologyAtSumIso,
    dualResolutionLayerRowHomologyAtDegreeIso]

/-- Original band, translated row, native row label and phase give the
physical reader component. -/
def productTotalKernelFirstPageBandPhysicalIso (p : ℕ) (q : ℤ) :
    (S₁.page 1).X ((p : ℤ), q) ≅ (R q).X (p : ℤ) :=
  productTotalKernelFirstPageBandIso M hneg p q ≪≫
    productTotalBandOriginalRowAtSumIso M hneg p q ≪≫
    M.dualResolutionRowHomologyTermIso (p : ℤ) q ≪≫
    (HomologicalComplex.eval C (.up ℤ) (p : ℤ)).mapIso
      ((R q).verticalIntegerSignTwistIso q)

/-- The physical cochain component is exactly the actual original band reader. -/
theorem productTotalKernelFirstPageBandPhysicalIso_hom_eq (p : ℕ) (q : ℤ) :
    (productTotalKernelFirstPageBandPhysicalIso M hneg p q).hom =
      (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.f (p : ℤ) := by
  simp only [productTotalKernelFirstPageBandPhysicalIso, Iso.trans_hom,
    Functor.mapIso_hom, HomologicalComplex.eval_map, Category.assoc,
    productTotalKernelFirstPageBand_originalRow_assoc,
    productTotalKernelFirstPagePhysicalRowIso_hom_f, dualResolutionTailE1TermIso,
    Iso.trans_hom]

/-- The phase retained by the actual band-to-physical-row component is exactly p times q. -/
theorem productTotalKernelFirstPageBandPhysicalIso_hom_phase (p : ℕ) (q : ℤ) :
    (productTotalKernelFirstPageBandPhysicalIso M hneg p q).hom =
      (productTotalKernelFirstPageBandIso M hneg p q).hom ≫
        (productTotalBandOriginalRowAtSumIso M hneg p q).hom ≫
        (M.dualResolutionRowHomologyTermIso (p : ℤ) q).hom ≫
          (((p : ℤ) * q).negOnePow • 𝟙 ((R q).X (p : ℤ))) := rfl

/-- The actual native D1 map agrees with the physical differential through
these same band readers. -/
theorem productTotalKernelFirstPageBandPhysicalIso_D1 (p : ℕ) (q : ℤ) :
    (S₁.page 1).d ((p : ℤ), q) ((p : ℤ) + 1, q) ≫
        (productTotalKernelFirstPageBandPhysicalIso M hneg (p + 1) q).hom =
      (productTotalKernelFirstPageBandPhysicalIso M hneg p q).hom ≫
        (R q).d (p : ℤ) ((p : ℤ) + 1) := by
  simpa only [productTotalKernelFirstPageBandPhysicalIso_hom_eq,
    Nat.cast_add, Nat.cast_one] using
      productTotalKernelFirstPagePhysicalRowIso_D1 M hneg (p : ℤ) q

/-- The actual native first-page domain is the original identity-ended E column
through its computed adjacent-band chart. -/
def productTotalKernelFirstPagePrimitiveColumnIso (p : ℕ) (q : ℤ) :
    (S₁.page 1).X ((p : ℤ), q) ≅
      productTotalNativeE1Column M hneg p ((p : ℤ) + q) :=
  productTotalKernelFirstPageBandIso M hneg p q ≪≫
    eqToIso (congrArg (productTotalNativeBand M hneg p (p + 1)).homology
      (show q + (p : ℤ) = (p : ℤ) + q from add_comm _ _)) ≪≫
    (productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).symm

/-- The primitive native E column reads the same actual physical row through
the constructed first-page domain comparison. -/
def productTotalNativeE1ColumnPhysicalIso (p : ℕ) (q : ℤ) :
    productTotalNativeE1Column M hneg p ((p : ℤ) + q) ≅ (R q).X (p : ℤ) :=
  (productTotalKernelFirstPagePrimitiveColumnIso M hneg p q).symm ≪≫
    productTotalKernelFirstPageBandPhysicalIso M hneg p q

end HomologicalComplex₂

