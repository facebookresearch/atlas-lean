/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalResolutionModelNaturality

/-!
# Localized comparison of actual bounded integer CE totals

Each original termwise bound earns its actual total augmentation isomorphism
in the native bounded-above derived category. The resulting comparison has
independently chosen source and target bounds, and is represented by every
supplied bicomplex map respecting the original stored augmentations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v w

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The bound is a witness of the boundedness property of the same original
cochain complex, and does not change its native minus-category object. -/
theorem originalCochainMinus_bound_independent (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) :
    originalCochainMinus A b hA = originalCochainMinus A b' hA' := rfl

/-- Valid bounds leave the actual cochain total object unchanged. -/
theorem totalCochainMinus_bound_independent (Q : CartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) :
    Q.totalCochainMinus b hA = Q.totalCochainMinus b' hA' := rfl

variable [HasDerivedCategory.{w} C]

/-- Compare two actual totals through their earned localized augmentations.
The two supplied bounds are independent witnesses on the original complex. -/
def localizedTotalComparisonIso (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q C).obj (P.totalCochainMinus bP hP) ≅
      (DerivedCategory.Minus.Q C).obj (Q.totalCochainMinus bQ hQ) :=
  P.localizedTotalAugmentationIso bP hP ≪≫
    (Q.localizedTotalAugmentationIso bQ hQ).symm

@[reassoc]
theorem localizedTotalComparisonIso_hom_augmentation
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (localizedTotalComparisonIso P Q bP bQ hP hQ).hom ≫
        (Q.localizedTotalAugmentationIso bQ hQ).hom =
      (P.localizedTotalAugmentationIso bP hP).hom := by
  let eP := P.localizedTotalAugmentationIso bP hP
  let eQ := Q.localizedTotalAugmentationIso bQ hQ
  change (eP.hom ≫ eQ.inv) ≫ eQ.hom = eP.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp]
theorem localizedTotalComparisonIso_refl (P : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (b : ℤ) (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    localizedTotalComparisonIso P P b b hA hA = Iso.refl _ := by
  apply Iso.ext
  exact (P.localizedTotalAugmentationIso b hA).hom_inv_id

/-- Three actual totals satisfy the comparison cocycle at three independent
valid bounds on the original complex. -/
theorem localizedTotalComparisonIso_trans (P Q R : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [R.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (bP bQ bR : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p))
    (hR : ∀ p : ℤ, p < bR → IsZero (A.X p)) :
    localizedTotalComparisonIso P Q bP bQ hP hQ ≪≫
        localizedTotalComparisonIso Q R bQ bR hQ hR =
      localizedTotalComparisonIso P R bP bR hP hR := by
  apply Iso.ext
  let eP := P.localizedTotalAugmentationIso bP hP
  let eQ := Q.localizedTotalAugmentationIso bQ hQ
  let eR := R.localizedTotalAugmentationIso bR hR
  change (eP.hom ≫ eQ.inv) ≫ (eQ.hom ≫ eR.inv) = eP.hom ≫ eR.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem originalCochainMinusMap_id (b b' : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p))
    (hA' : ∀ p : ℤ, p < b' → IsZero (A.X p)) :
    originalCochainMinusMap (𝟙 A) b b' hA hA' =
      𝟙 (originalCochainMinus A b hA) := by
  apply ObjectProperty.hom_ext
  exact (ChainComplex.cochainComplexEquivalence C).functor.map_id A

/-- Every supplied augmentation-compatible bicomplex map represents the
comparison after localization of its actual bounded total map. -/
theorem localizedTotalMap_eq_localizedTotalComparisonIso
    (P Q : CartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    (t : P.bicomplex ⟶ Q.bicomplex)
    (ht : colZeroMap t ≫ Q.aug = P.aug) (bP bQ : ℤ)
    (hP : ∀ p : ℤ, p < bP → IsZero (A.X p))
    (hQ : ∀ p : ℤ, p < bQ → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q C).map (P.totalCochainMinusMap Q t bP bQ hP hQ) =
      (localizedTotalComparisonIso P Q bP bQ hP hQ).hom := by
  let eQ := Q.localizedTotalAugmentationIso bQ hQ
  have hs : colZeroMap t ≫ Q.aug = P.aug ≫ 𝟙 A :=
    ht.trans (Category.comp_id _).symm
  have h := P.localizedTotalAugmentationIso_naturality Q (𝟙 A) t hs bP bQ hP hQ
  rw [originalCochainMinusMap_id, Functor.map_id, Category.comp_id] at h
  apply (cancel_mono eQ.hom).1
  exact h.trans (P.localizedTotalComparisonIso_hom_augmentation Q bP bQ hP hQ).symm

/-- Actual original maps and two compatible bicomplex maps give the localized
comparison square, with independent valid bounds for all four CE models. -/
@[reassoc]
theorem localizedTotalComparisonIso_naturality
    (PA QA : CartanEilenbergResolutionInt A)
    (PB QB : CartanEilenbergResolutionInt B)
    [PA.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [QA.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [PB.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [QB.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]
    [(resolutionZeroTarget B).HasTotal (ComplexShape.down ℤ)]
    (f : A ⟶ B) (t : PA.bicomplex ⟶ PB.bicomplex)
    (z : QA.bicomplex ⟶ QB.bicomplex)
    (ht : colZeroMap t ≫ PB.aug = PA.aug ≫ f)
    (hz : colZeroMap z ≫ QB.aug = QA.aug ≫ f)
    (bPA bQA bPB bQB : ℤ)
    (hPA : ∀ p : ℤ, p < bPA → IsZero (A.X p))
    (hQA : ∀ p : ℤ, p < bQA → IsZero (A.X p))
    (hPB : ∀ p : ℤ, p < bPB → IsZero (B.X p))
    (hQB : ∀ p : ℤ, p < bQB → IsZero (B.X p)) :
    (DerivedCategory.Minus.Q C).map
        (PA.totalCochainMinusMap PB t bPA bPB hPA hPB) ≫
        (localizedTotalComparisonIso PB QB bPB bQB hPB hQB).hom =
      (localizedTotalComparisonIso PA QA bPA bQA hPA hQA).hom ≫
        (DerivedCategory.Minus.Q C).map
          (QA.totalCochainMinusMap QB z bQA bQB hQA hQB) := by
  let L := DerivedCategory.Minus.Q C
  let ePA := PA.localizedTotalAugmentationIso bPA hPA
  let eQA := QA.localizedTotalAugmentationIso bQA hQA
  let ePB := PB.localizedTotalAugmentationIso bPB hPB
  let eQB := QB.localizedTotalAugmentationIso bQB hQB
  let a := L.map (originalCochainMinusMap f bPA bPB hPA hPB)
  let u := L.map (PA.totalCochainMinusMap PB t bPA bPB hPA hPB)
  let v := L.map (QA.totalCochainMinusMap QB z bQA bQB hQA hQB)
  have hP : u ≫ ePB.hom = ePA.hom ≫ a :=
    PA.localizedTotalAugmentationIso_naturality PB f t ht bPA bPB hPA hPB
  have hQ : v ≫ eQB.hom = eQA.hom ≫ a :=
    QA.localizedTotalAugmentationIso_naturality QB f z hz bQA bQB hQA hQB
  change u ≫ (ePB.hom ≫ eQB.inv) = (ePA.hom ≫ eQA.inv) ≫ v
  apply (cancel_mono eQB.hom).1
  calc
    (u ≫ (ePB.hom ≫ eQB.inv)) ≫ eQB.hom = u ≫ ePB.hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    _ = ePA.hom ≫ a := hP
    _ = ePA.hom ≫ (eQA.inv ≫ (eQA.hom ≫ a)) :=
      congrArg (fun k => ePA.hom ≫ k) (eQA.inv_hom_id_assoc a).symm
    _ = ePA.hom ≫ (eQA.inv ≫ (v ≫ eQB.hom)) :=
      congrArg (fun k => ePA.hom ≫ (eQA.inv ≫ k)) hQ.symm
    _ = ((ePA.hom ≫ eQA.inv) ≫ v) ≫ eQB.hom := by
      simp only [Category.assoc]

end CategoryTheory.CartanEilenbergResolutionInt
