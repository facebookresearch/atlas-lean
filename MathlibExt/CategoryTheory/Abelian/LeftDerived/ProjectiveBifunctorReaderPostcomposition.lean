/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ResolutionReaderPostcomposition
public import MathlibExt.CategoryTheory.Abelian.BifunctorPartialExactness
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ExactPostcomposition
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalMap

/-!
# The two common-total reader clients

The public raw resolution-reader naturality lemma applies to both partial
derivations of a biadditive functor. In each case the raw map is the original
total augmentation followed by the inverse original single-column chart.
Native finite-total transport proves the required chain-map equation.

The two statements use the existing partial-derived composition maps and
the two existing readers. They define no comparison factory and leave the
original unit maps unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE uE' vE'

namespace CategoryTheory.Functor

private theorem augmentation_inverse_chart_transport
    {E : Type*} [Category* E] [Abelian E]
    {E' : Type*} [Category* E'] [Abelian E'] (H : E ⥤ E') [H.Additive]
    {T R M : ChainComplex E ℕ} {T' R' : ChainComplex E' ℕ}
    (a : T ⟶ R) (a' : T' ⟶ R') (χ : M ≅ R)
    (χ' : (H.mapHomologicalComplex (.down ℕ)).obj M ≅ R')
    (t : (H.mapHomologicalComplex (.down ℕ)).obj T ⟶ T')
    (s : (H.mapHomologicalComplex (.down ℕ)).obj R ⟶ R')
    (ha : (H.mapHomologicalComplex (.down ℕ)).map a ≫ s = t ≫ a')
    (hχ : (H.mapHomologicalComplex (.down ℕ)).map χ.hom ≫ s = χ'.hom) :
    (H.mapHomologicalComplex (.down ℕ)).map (a ≫ χ.inv) = t ≫ a' ≫ χ'.inv := by
  have hχinv : s ≫ χ'.inv = (H.mapHomologicalComplex (.down ℕ)).map χ.inv := by
    apply (cancel_epi ((H.mapHomologicalComplex (.down ℕ)).map χ.hom)).mp
    calc
      _ = χ'.hom ≫ χ'.inv := by rw [← Category.assoc, hχ]
      _ = 𝟙 _ := χ'.hom_inv_id
      _ = _ := by rw [← Functor.map_comp, χ.hom_inv_id, Functor.map_id]
  rw [Functor.map_comp, ← hχinv, ← Category.assoc, ha, Category.assoc]

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {E' : Type uE'} [Category.{vE'} E'] [Abelian E']
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [ProjectivePartialExact F]
  (H : E ⥤ E') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

private theorem original_total_models_transport
    {X : C₁} {Y : C₂} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    let FH := F ⋙ (whiskeringRight C₂ E E').obj H
    let t := HomologicalComplex₂.firstQuadrantMapTotalIso H
      (projectiveResolutionBifunctorBicomplex F P Q)
    (H.mapHomologicalComplex (.down ℕ)).map
        (projectiveResolutionBifunctorRightTotalAugmentation F P Q ≫
          (projectiveResolutionBifunctorRightSingleTotalIso F P Q).inv) =
      t.hom ≫ projectiveResolutionBifunctorRightTotalAugmentation FH P Q ≫
        (projectiveResolutionBifunctorRightSingleTotalIso FH P Q).inv ∧
    (H.mapHomologicalComplex (.down ℕ)).map
        (projectiveResolutionBifunctorLeftTotalAugmentation F P Q ≫
          (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).inv) =
      t.hom ≫ projectiveResolutionBifunctorLeftTotalAugmentation FH P Q ≫
        (projectiveResolutionBifunctorLeftSingleTotalIso FH P Q).inv := by
  let FH := F ⋙ (whiskeringRight C₂ E E').obj H
  let B := projectiveResolutionBifunctorBicomplex F P Q
  let BR := ((F.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)).obj P.complex).obj
    ((ChainComplex.single₀ C₂).obj Y)
  let BL := ((F.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)).obj
    ((ChainComplex.single₀ C₁).obj X)).obj Q.complex
  let t := HomologicalComplex₂.firstQuadrantMapTotalIso H B
  let sR := HomologicalComplex₂.firstQuadrantMapTotalIso H BR
  let sL := HomologicalComplex₂.firstQuadrantMapTotalIso H BL
  have haR : (H.mapHomologicalComplex (.down ℕ)).map
      (projectiveResolutionBifunctorRightTotalAugmentation F P Q) ≫ sR.hom =
        t.hom ≫ projectiveResolutionBifunctorRightTotalAugmentation FH P Q :=
    HomologicalComplex₂.firstQuadrantMapTotalIso_hom_naturality H
      (projectiveResolutionBifunctorRightAugmentation F P Q)
  have haL : (H.mapHomologicalComplex (.down ℕ)).map
      (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) ≫ sL.hom =
        t.hom ≫ projectiveResolutionBifunctorLeftTotalAugmentation FH P Q := by
    rw [projectiveResolutionBifunctorLeftTotalAugmentation_eq_native,
      projectiveResolutionBifunctorLeftTotalAugmentation_eq_native]
    exact HomologicalComplex₂.firstQuadrantMapTotalIso_hom_naturality H
      (projectiveResolutionBifunctorLeftAugmentation F P Q)
  have hχR : (H.mapHomologicalComplex (.down ℕ)).map
      (projectiveResolutionBifunctorRightSingleTotalIso F P Q).hom ≫ sR.hom =
        (projectiveResolutionBifunctorRightSingleTotalIso FH P Q).hom := by
    apply HomologicalComplex.Hom.ext
    intro k
    change H.map ((projectiveResolutionBifunctorRightSingleTotalIso F P Q).hom.f k) ≫
      (HomologicalComplex₂.firstQuadrantMapTotalXIso H BR k).hom =
        (projectiveResolutionBifunctorRightSingleTotalIso FH P Q).hom.f k
    rw [projectiveResolutionBifunctorRightSingleTotalIso_hom_f,
      projectiveResolutionBifunctorRightSingleTotalIso_hom_f]
    exact HomologicalComplex₂.map_ιTotal_comp_firstQuadrantMapTotalXIso_hom
      H BR k 0 k (Nat.add_zero k)
  have hχL : (H.mapHomologicalComplex (.down ℕ)).map
      (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).hom ≫ sL.hom =
        (projectiveResolutionBifunctorLeftSingleTotalIso FH P Q).hom := by
    apply HomologicalComplex.Hom.ext
    intro k
    change H.map ((projectiveResolutionBifunctorLeftSingleTotalIso F P Q).hom.f k) ≫
      (HomologicalComplex₂.firstQuadrantMapTotalXIso H BL k).hom =
        (projectiveResolutionBifunctorLeftSingleTotalIso FH P Q).hom.f k
    rw [projectiveResolutionBifunctorLeftSingleTotalIso_hom_f,
      projectiveResolutionBifunctorLeftSingleTotalIso_hom_f]
    exact HomologicalComplex₂.map_ιTotal_comp_firstQuadrantMapTotalXIso_hom
      H BL 0 k k (Nat.zero_add k)
  exact ⟨augmentation_inverse_chart_transport H _ _ _ _ t.hom sR.hom haR hχR,
    augmentation_inverse_chart_transport H _ _ _ _ t.hom sL.hom haL hχL⟩

/-- The first common-total reader is a client of raw resolution-reader
exact target naturality with its original augmentation and chart. -/
theorem projectiveBifunctorFirstDerivedReader_exact_postcomposition
    (X : C₁) (Y : C₂) (n : ℕ) :
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    let FH := F ⋙ (whiskeringRight C₂ E E').obj H
    let t := HomologicalComplex₂.firstQuadrantMapTotalIso H
      (projectiveResolutionBifunctorBicomplex F P Q)
    H.map (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫
      ((F.flip.obj Y).leftDerivedCompIsoOfPreservesHomology H n).hom.app X =
        ((mapHomologyFunctorIso n H).app (projectiveResolutionBifunctorTotal F P Q)).inv ≫
          homologyMap t.hom n ≫ (projectiveBifunctorFirstDerivedReader FH P Q n).hom := by
  let P := projectiveResolution X
  let Q := projectiveResolution Y
  let FH := F ⋙ (whiskeringRight C₂ E E').obj H
  let t := HomologicalComplex₂.firstQuadrantMapTotalIso H
    (projectiveResolutionBifunctorBicomplex F P Q)
  have hd := (original_total_models_transport F H P Q).1
  have h := leftDerivedCompIsoOfPreservesHomology_hom_naturality_reader (F.flip.obj Y) H X
    (projectiveResolutionBifunctorRightTotalAugmentation F P Q ≫
      (projectiveResolutionBifunctorRightSingleTotalIso F P Q).inv)
    (projectiveResolutionBifunctorRightTotalAugmentation FH P Q ≫
      (projectiveResolutionBifunctorRightSingleTotalIso FH P Q).inv) t.hom hd n
  simpa only [projectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.symm_hom,
    homologyMapIso, asIso_hom, Functor.mapIso_inv, homologyMap_comp, Category.assoc] using h

/-- The second common-total reader is the other client of the same raw
resolution lemma, with the original first-resolution augmentation. -/
theorem projectiveBifunctorSecondDerivedReader_exact_postcomposition
    (X : C₁) (Y : C₂) (n : ℕ) :
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    let FH := F ⋙ (whiskeringRight C₂ E E').obj H
    let t := HomologicalComplex₂.firstQuadrantMapTotalIso H
      (projectiveResolutionBifunctorBicomplex F P Q)
    H.map (projectiveBifunctorSecondDerivedReader F P Q n).hom ≫
      ((F.obj X).leftDerivedCompIsoOfPreservesHomology H n).hom.app Y =
        ((mapHomologyFunctorIso n H).app (projectiveResolutionBifunctorTotal F P Q)).inv ≫
          homologyMap t.hom n ≫ (projectiveBifunctorSecondDerivedReader FH P Q n).hom := by
  let P := projectiveResolution X
  let Q := projectiveResolution Y
  let FH := F ⋙ (whiskeringRight C₂ E E').obj H
  let t := HomologicalComplex₂.firstQuadrantMapTotalIso H
    (projectiveResolutionBifunctorBicomplex F P Q)
  have hd := (original_total_models_transport F H P Q).2
  have h := leftDerivedCompIsoOfPreservesHomology_hom_naturality_reader (F.obj X) H Y
    (projectiveResolutionBifunctorLeftTotalAugmentation F P Q ≫
      (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).inv)
    (projectiveResolutionBifunctorLeftTotalAugmentation FH P Q ≫
      (projectiveResolutionBifunctorLeftSingleTotalIso FH P Q).inv) t.hom hd n
  simpa only [projectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.symm_hom,
    homologyMapIso, asIso_hom, Functor.mapIso_inv, homologyMap_comp, Category.assoc] using h

end CategoryTheory.Functor
