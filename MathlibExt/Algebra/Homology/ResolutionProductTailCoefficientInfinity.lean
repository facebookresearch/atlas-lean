/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientMaps
public import MathlibExt.Algebra.Homology.SpectralObject.FirstPageMapNaturality

/-!
# Coefficient naturality of the genuine infinity comparison

The mapped bicomplex transformation preserves the original first-page
interval and physical layer comparisons. Consequently, its native infinity
map intertwines the common-boundary quotient comparison and the map from
the homology-image grade of the chosen total.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject CategoryTheory.SpectralSequence
open HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => ((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K
local notation "KG" => ((G.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]

private abbrev adjacentArrow (p : ℤ) : ((-(p + 1) : ℤ) : EInt) ⟶ ((-p : ℤ) : EInt) :=
  homOfLE (by simp; omega)

@[reassoc]
private theorem diagramMap_negCutIso (p : ℤ) :
    (diagramMap K α).app ((-p : ℤ) : EInt) ≫ (KG.dualResolutionTailNegCutIso p).hom =
      (KF.dualResolutionTailNegCutIso p).hom ≫ tailMap K α p := by
  rw [diagramMap_app_coe]
  dsimp only [dualResolutionTailNegCutIso]
  have transport {a b : ℤ} (h : a = b) :
      tailMap K α a ≫ (eqToIso (congrArg KG.dualResolutionTail h)).hom =
        (eqToIso (congrArg KF.dualResolutionTail h)).hom ≫ tailMap K α b := by
    subst b
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact transport (neg_neg p)

private theorem intervalCoefficient_naturality (p : ℤ) :
    (intervalQuotientNatTrans (diagramMap K α)).app (mk₁ (adjacentArrow p)) ≫
        (KG.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom =
      (KF.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom ≫ layerMap K α p := by
  apply (cancel_epi (cokernel.π (KF.dualResolutionTailEIntFunctor.map (adjacentArrow p)))).1
  simp only [Category.assoc, intervalQuotientNatTrans_π_assoc,
    dualResolutionTailIntervalComplexIso_π, dualResolutionTailIntervalComplexIso_π_assoc,
    diagramMap_negCutIso_assoc, layerMap_π]

private theorem intervalHomologyCoefficient_naturality (p n : ℤ) :
    ((spectralObjectMap K α).hom n).app (mk₁ (adjacentArrow p)) ≫
        (KG.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom =
      (KF.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom ≫
        homologyMap (layerMap K α p) n := by
  change homologyMap ((intervalQuotientNatTrans (diagramMap K α)).app (mk₁ (adjacentArrow p))) n ≫
      homologyMap (KG.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom n =
    homologyMap (KF.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom n ≫
      homologyMap (layerMap K α p) n
  rw [← homologyMap_comp, ← homologyMap_comp, intervalCoefficient_naturality]

open ResolutionProductTailCommonBoundary

/-- The mapped coefficient transformation preserves the original physical first-page comparison. -/
@[reassoc]
theorem firstPage_naturality (p q : ℤ) :
    ((spectralSequenceMap K α).hom 1 le_rfl).f (p, q) ≫ (finiteStageFirstLayerIso KG p q).hom =
      (finiteStageFirstLayerIso KF p q).hom ≫ homologyMap (layerMap K α p) (p + q) := by
  rw [finiteStageFirstLayerIso_eq_original, finiteStageFirstLayerIso_eq_original]
  let eF := KF.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1; omega) rfl (p + q) rfl
  let eG := KG.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1; omega) rfl (p + q) rfl
  have h : ((spectralSequenceMap K α).hom 1 le_rfl).f (p, q) ≫ eG.hom =
      eF.hom ≫ ((spectralObjectMap K α).hom (p + q)).app (mk₁ (adjacentArrow p)) :=
    (spectralObjectMap K α).spectralSequenceFirstPageXIso_naturality
      coreE₁DecreasingCohomological (p, q) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
      (by congr 1; omega) rfl (p + q) rfl
  change ((spectralSequenceMap K α).hom 1 le_rfl).f (p, q) ≫
      (eG.hom ≫ (KG.dualResolutionTailIntervalHomologyIso p (p + 1) (p + q) (by omega)).hom) =
    (eF.hom ≫ (KF.dualResolutionTailIntervalHomologyIso p (p + 1) (p + q) (by omega)).hom) ≫
      homologyMap (layerMap K α p) (p + q)
  rw [← Category.assoc, h, Category.assoc, intervalHomologyCoefficient_naturality, ← Category.assoc]

variable [HasCountableProducts D] [LocallySmall.{vD} D] [WellPowered.{vD} D]
  [HasWidePullbacks.{vD} D] [HasCoproducts.{vD} D]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

local notation "hF" => (fun i j h => F.op.map_isZero (hz i j h))
local notation "hG" => (fun i j h => G.op.map_isZero (hz i j h))

/-- The genuine infinity map induced by an arbitrary additive coefficient transformation. -/
def infinityMap (p q : ℤ) : initialPageInfinity KF.dualResolutionTailSpectralSequence (p, q) ⟶
    initialPageInfinity KG.dualResolutionTailSpectralSequence (p, q) :=
  initialPageInfinityMap (spectralSequenceMap K α) (p, q)

/-- The original infinity detected-quotient comparison intertwines the coefficient maps. -/
@[reassoc]
theorem infinityDetectedIso_naturality (p q : ℤ) :
    infinityMap K α p q ≫ (originalInitialInfinityDetectedIsoAll KG hG p q).hom =
      (originalInitialInfinityDetectedIsoAll KF hF p q).hom ≫ detectedQuotientMap K α p (p + q) :=
  originalInitialInfinityDetectedIso_naturality (tailMap K α) (totalMap K α)
    (tailMap_cutoff K α) (tailMap_inclusion K α) hF hG (spectralSequenceMap K α)
    (firstPage_naturality K α) p q

/-- The inverse comparison preserves the same original coefficient maps. -/
@[reassoc]
theorem infinityDetectedIso_inv_naturality (p q : ℤ) :
    detectedQuotientMap K α p (p + q) ≫ (originalInitialInfinityDetectedIsoAll KG hG p q).inv =
      (originalInitialInfinityDetectedIsoAll KF hF p q).inv ≫ infinityMap K α p q :=
  originalInitialInfinityDetectedIso_inv_naturality (tailMap K α) (totalMap K α)
    (tailMap_cutoff K α) (tailMap_inclusion K α) hF hG (spectralSequenceMap K α)
    (firstPage_naturality K α) p q

/-- The original total-homology grade maps into the genuine infinity quotient. -/
def gradeToInfinity (p q : ℤ) : grade KF p (p + q) ⟶
    initialPageInfinity KF.dualResolutionTailSpectralSequence (p, q) :=
  gradeToFiniteDetectedQuotient KF p (p + q) ≫
    (originalInitialInfinityDetectedIsoAll KF hF p q).inv

/-- The total-homology grade-to-infinity map is natural in additive coefficients. -/
@[reassoc]
theorem gradeToInfinity_naturality (p q : ℤ) :
    gradeMap K α p (p + q) ≫ gradeToInfinity (F := G) K hz p q =
      gradeToInfinity (F := F) K hz p q ≫ infinityMap K α p q := by
  dsimp only [gradeToInfinity]
  rw [← Category.assoc, gradeToDetected_naturality, Category.assoc,
    infinityDetectedIso_inv_naturality K α hz p q, ← Category.assoc]

end HomologicalComplex₂.ResolutionProductTailCoefficient
