/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHypercohomologyCoefficients

/-!
# Comparing supplied CE models by an actual resolution isomorphism

For two supplied CE resolutions of the same integer cochain complex,
an isomorphism of their actual bicomplexes which preserves the augmentation
gives an isomorphism in the native model category. The construction uses
the native comma and induced-category isomorphisms; its forward model
map has the inverse bicomplex lift because model morphisms are opposite
augmentation squares.

On any structural domain retaining both models and their actual mapped
totals, the existing functors give isomorphisms of the specified totals,
the complete spectral sequences and every integer cohomology degree.
The original complex map is the identity, so the standard ordinary
second-page chart is preserved without changing `HᑫA` or `RᵖF`.
Additive coefficient transformations commute with these same comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open HomologicalComplex₂.ResolutionProductTailComplexMorphism

universe uC vC uD vD

namespace CochainComplex.SpecifiedCE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ}
  (QA QB : CochainComplex.InjectiveCartanEilenbergResolutionInt A)
  (e : QA.bicomplex ≅ QB.bicomplex)
  (he : colZeroMap e.hom ≫ QB.aug = QA.aug)

/-- An actual augmentation-preserving bicomplex isomorphism gives an
isomorphism of the two supplied native CE models over the same complex. -/
def resolutionModelIso :
    ({ complex := A, resolution := QA } : Models C) ≅
      ({ complex := A, resolution := QB } : Models C) := by
  let X : Augmentations C := Model.augmentation C { complex := A, resolution := QA }
  let Y : Augmentations C := Model.augmentation C { complex := A, resolution := QB }
  let a : X ≅ Y := Comma.isoMk e (Iso.refl A.op) (by
    change colZeroMap e.hom ≫ QB.aug = QA.aug ≫ 𝟙 A.op
    simpa only [Category.comp_id] using he)
  exact InducedCategory.isoMk a.symm.op

/-- The forward model comparison retains the actual inverse bicomplex map. -/
@[simp]
theorem resolutionModelIso_hom_lift : lift (resolutionModelIso QA QB e he).hom = e.inv := rfl

/-- The inverse model comparison retains the actual forward bicomplex map. -/
@[simp]
theorem resolutionModelIso_inv_lift : lift (resolutionModelIso QA QB e he).inv = e.hom := rfl

/-- The comparison fixes the original complex, including its original differential. -/
@[simp]
theorem resolutionModelIso_hom_complex :
    (complexFunctor C).map (resolutionModelIso QA QB e he).hom = 𝟙 A := rfl

/-- The inverse comparison fixes that same original complex. -/
@[simp]
theorem resolutionModelIso_inv_complex :
    (complexFunctor C).map (resolutionModelIso QA QB e he).inv = 𝟙 A := rfl

variable (P : ObjectProperty (Models C))
  (hQA : P { complex := A, resolution := QA })
  (hQB : P { complex := A, resolution := QB })

/-- The native full-subcategory isomorphism retains the two actual
structural-domain witnesses; no comparison isomorphism is assumed. -/
def resolutionModelIsoIn :
    (⟨{ complex := A, resolution := QA }, hQA⟩ : P.FullSubcategory) ≅
      (⟨{ complex := A, resolution := QB }, hQB⟩ : P.FullSubcategory) :=
  ObjectProperty.isoMk (resolutionModelIso QA QB e he)

local notation "κ" => resolutionModelIsoIn QA QB e he P hQA hQB

variable (F : C ⥤ D) [F.Additive]
  [hF : ∀ X : P.FullSubcategory,
    (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]

local instance : (F.op.mapBicomplexInt QA.bicomplex).HasTotal (.down ℤ) :=
  hF ⟨{ complex := A, resolution := QA }, hQA⟩

local instance : (F.op.mapBicomplexInt QB.bicomplex).HasTotal (.down ℤ) :=
  hF ⟨{ complex := A, resolution := QB }, hQB⟩

/-- The given model isomorphism compares the two original specified product totals. -/
def resolutionTotalIso :
    (F.op.mapBicomplexInt QA.bicomplex).dualResolutionTotal ≅
      (F.op.mapBicomplexInt QB.bicomplex).dualResolutionTotal :=
  (totalFunctor P F).mapIso κ

/-- The same native model isomorphism compares every page of the full sequences. -/
def resolutionSpectralSequenceIso :
    (F.op.mapBicomplexInt QA.bicomplex).dualResolutionTailSpectralSequence ≅
      (F.op.mapBicomplexInt QB.bicomplex).dualResolutionTailSpectralSequence :=
  (fullSpectralSequenceFunctor P F).mapIso κ

/-- Native total homology gives the comparison in each original integer degree. -/
def resolutionHomologyIso (n : ℤ) :
    (F.op.mapBicomplexInt QA.bicomplex).dualResolutionTotal.homology n ≅
      (F.op.mapBicomplexInt QB.bicomplex).dualResolutionTotal.homology n :=
  (hypercohomologyDegreeFunctor P F n).mapIso κ

/-- Every actual page and bidegree inherits the same native functorial comparison. -/
def resolutionPageIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    (((F.op.mapBicomplexInt QA.bicomplex).dualResolutionTailSpectralSequence).page r hr).X pq ≅
      (((F.op.mapBicomplexInt QB.bicomplex).dualResolutionTailSpectralSequence).page r hr).X pq :=
  (pageTermFunctor P F r hr pq).mapIso κ

/-- The total comparison is the literal native map of the inverse bicomplex lift. -/
@[simp]
theorem resolutionTotalIso_hom : (resolutionTotalIso QA QB e he P hQA hQB F).hom =
    oppositeTotalMap (F.op.mapBicomplexIntFunctor.map e.inv) := rfl

/-- The full-sequence comparison retains that same actual inverse lift. -/
@[simp]
theorem resolutionSpectralSequenceIso_hom :
    (resolutionSpectralSequenceIso QA QB e he P hQA hQB F).hom =
      spectralSequenceHom (F.op.mapBicomplexIntFunctor.map e.inv) := rfl

/-- Every cohomology comparison is the native homology map of the same total map. -/
@[simp]
theorem resolutionHomologyIso_hom (n : ℤ) :
    (resolutionHomologyIso QA QB e he P hQA hQB F n).hom =
      homologyMap (oppositeTotalMap (F.op.mapBicomplexIntFunctor.map e.inv)) n := rfl

section Ordinary

variable [HasInjectiveResolutions C]

/-- Since the original complex map is the identity, the actual second-page
comparison preserves its standard ordinary `RᵖF(HᑫA)` computing arrow. -/
@[reassoc]
theorem resolutionPageIso_computing (p : ℕ) (q : ℤ) :
    (resolutionPageIso QA QB e he P hQA hQB F 2 (by omega) ((p : ℤ), q)).hom ≫
        (QB.secondFamilyPageTwoDerivedIso F p q).hom =
      (QA.secondFamilyPageTwoDerivedIso F p q).hom := by
  have h := (secondPageNatIso P F p q).hom.naturality κ.hom
  have hbase : (complexFunctor C).map κ.hom.hom = 𝟙 A := rfl
  change (resolutionPageIso QA QB e he P hQA hQB F 2 (by omega) ((p : ℤ), q)).hom ≫
      (QB.secondFamilyPageTwoDerivedIso F p q).hom =
    (QA.secondFamilyPageTwoDerivedIso F p q).hom ≫
      (F.rightDerived p).map (homologyMap ((complexFunctor C).map κ.hom.hom) q) at h
  rw [hbase, homologyMap_id, Functor.map_id, Category.comp_id] at h
  exact h

/-- The canonical native degree-zero unit has the same image in the two
actual second pages under the augmentation-preserving resolution comparison. -/
@[reassoc]
theorem resolutionPageIso_unit (q : ℤ) :
    F.toRightDerivedZero.app (A.homology q) ≫ (QA.secondFamilyPageTwoDerivedIso F 0 q).inv ≫
        (resolutionPageIso QA QB e he P hQA hQB F 2 (by omega) (0, q)).hom =
      F.toRightDerivedZero.app (A.homology q) ≫ (QB.secondFamilyPageTwoDerivedIso F 0 q).inv := by
  apply (cancel_mono (QB.secondFamilyPageTwoDerivedIso F 0 q).hom).1
  simp only [Category.assoc]
  rw [resolutionPageIso_computing QA QB e he P hQA hQB F 0 q]
  simp only [Iso.inv_hom_id, Category.comp_id]

end Ordinary

variable {G : C ⥤ D} [G.Additive]
  [∀ X : P.FullSubcategory,
    (G.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]
  (α : F ⟶ G)

/-- An additive coefficient transformation commutes with the actual
resolution comparison on the entire native spectral sequence. -/
theorem resolutionSpectralSequenceIso_coefficient :
    (fullSpectralSequenceFunctor P F).map κ.hom ≫ (fullSequenceCoefficient P α).app _ =
      (fullSequenceCoefficient P α).app _ ≫ (fullSpectralSequenceFunctor P G).map κ.hom :=
  (fullSequenceCoefficient P α).naturality κ.hom

/-- The same coefficient square retains every integer total-cohomology map. -/
theorem resolutionHomologyIso_coefficient (n : ℤ) :
    (hypercohomologyDegreeFunctor P F n).map κ.hom ≫ (hypercohomologyCoefficient P α n).app _ =
      (hypercohomologyCoefficient P α n).app _ ≫
        (hypercohomologyDegreeFunctor P G n).map κ.hom :=
  (hypercohomologyCoefficient P α n).naturality κ.hom

end CochainComplex.SpecifiedCE
