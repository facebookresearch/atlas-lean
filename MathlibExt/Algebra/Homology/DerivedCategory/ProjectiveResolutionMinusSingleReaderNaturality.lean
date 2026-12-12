/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleCounitNormalization

/-!
# Naturality of bounded-above singleton readers

The comparison with ordinary left derivation is natural in strict resolution
maps and coefficient transformations. Both comparisons retain the same
extension-by-zero homology chart and projective-resolution computation.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- Extension homology is natural in the actual projective-resolution map. -/
@[reassoc]
theorem coefficientExtendHomologyIso_naturality {Y : C} (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) (p : ℕ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') (-(p : ℤ)) ≫
        (Q.coefficientExtendHomologyIso F p).hom =
      (P.coefficientExtendHomologyIso F p).hom ≫
        homologyMap ((F.mapHomologicalComplex (.down ℕ)).map φ.hom) p := by
  have h := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).inv.naturality φ.hom
  have hh := congrArg (HomologicalComplex.homologyFunctor D (.up ℤ) (-(p : ℤ))).map h
  simp only [Functor.map_comp] at hh
  simp only [coefficientExtendHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, hh, Category.assoc]
  exact congrArg (fun a => homologyMap
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).inv.app P.complex)
        (-(p : ℤ)) ≫ a)
    (HomologicalComplex.extendHomologyIso_hom_naturality
      ((F.mapHomologicalComplex (.down ℕ)).map φ.hom) ComplexShape.embeddingDownNat
        (rfl : ComplexShape.embeddingDownNat.f p = -(p : ℤ)))

private theorem coefficientExtendInverse_coefficient
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) :
    (α.mapHomologicalComplex (.up ℤ)).app P.cochainComplex ≫
        (G.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).inv.app P.complex =
      (F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).inv.app P.complex ≫
        extendMap ((α.mapHomologicalComplex (.down ℕ)).app P.complex)
          ComplexShape.embeddingDownNat := by
  let e := ComplexShape.embeddingDownNat
  let δ := (α.mapHomologicalComplex (.down ℕ)).app P.complex
  ext i
  by_cases h : ∃ p : ℕ, e.f p = i
  · obtain ⟨p, hp⟩ := h
    apply (cancel_mono (((G.mapHomologicalComplex (.down ℕ)).obj P.complex).extendXIso e hp).hom).1
    change (α.app (P.cochainComplex.X i) ≫
      ((G.mapHomologicalComplexExtendIso e).inv.app P.complex).f i) ≫ _ =
        (((F.mapHomologicalComplexExtendIso e).inv.app P.complex).f i ≫
          (extendMap δ e).f i) ≫ _
    simp only [Category.assoc, extendMap_f δ e hp, Iso.inv_hom_id, Category.comp_id]
    rw [G.mapHomologicalComplexExtendIso_inv_app_f_comp e P.complex p i hp,
      F.mapHomologicalComplexExtendIso_inv_app_f_comp_assoc e P.complex p i hp]
    change α.app ((P.complex.extend e).X i) ≫ G.map (P.complex.extendXIso e hp).hom =
      F.map (P.complex.extendXIso e hp).hom ≫ α.app (P.complex.X p)
    exact (α.naturality (P.complex.extendXIso e hp).hom).symm
  · exact (((G.mapHomologicalComplex (.down ℕ)).obj P.complex).isZero_extend_X e i
      (fun p hp => h ⟨p, hp⟩)).eq_of_tgt _ _

/-- Extension homology is natural in the coefficient transformation. -/
@[reassoc]
theorem coefficientExtendHomologyIso_coefficient_naturality
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (p : ℕ) :
    homologyMap ((α.mapHomologicalComplex (.up ℤ)).app P.cochainComplex) (-(p : ℤ)) ≫
        (P.coefficientExtendHomologyIso G p).hom =
      (P.coefficientExtendHomologyIso F p).hom ≫
        homologyMap ((α.mapHomologicalComplex (.down ℕ)).app P.complex) p := by
  have h := P.coefficientExtendInverse_coefficient F α
  have hh := congrArg (HomologicalComplex.homologyFunctor D (.up ℤ) (-(p : ℤ))).map h
  simp only [Functor.map_comp] at hh
  simp only [coefficientExtendHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, hh, Category.assoc]
  exact congrArg (fun a => homologyMap
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).inv.app P.complex)
        (-(p : ℤ)) ≫ a)
    (HomologicalComplex.extendHomologyIso_hom_naturality
      ((α.mapHomologicalComplex (.down ℕ)).app P.complex) ComplexShape.embeddingDownNat
        (rfl : ComplexShape.embeddingDownNat.f p = -(p : ℤ)))

variable [EnoughProjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- The bounded-derived cohomology model is natural in strict resolution maps. -/
@[reassoc]
theorem minusSingleModelCohomologyIso_naturality {Y : C} (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) (n : ℤ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).map
        (F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map (singleMinusInputMap f))) ≫
        (Q.minusSingleModelCohomologyIso F n).hom =
      (P.minusSingleModelCohomologyIso F n).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') n := by
  let H := DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n
  let a := F.leftDerivedFunctorMinus.map
    ((DerivedCategory.Minus.Q C).map (singleMinusInputMap f))
  let b := (DerivedCategory.Minus.Q D).map (F.mapCochainComplexMinus.map (minusModelMap φ))
  let eP := (DerivedCategory.homologyFunctorFactors D n).hom.app
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
  let eQ := (DerivedCategory.homologyFunctorFactors D n).hom.app
    ((F.mapHomologicalComplex (.up ℤ)).obj Q.cochainComplex)
  have h : H.map b ≫ eQ = eP ≫ homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.naturality
      ((F.mapHomologicalComplex (.up ℤ)).map φ.hom')
  change H.map a ≫ (H.map (Q.minusSingleModelIso F).hom ≫ eQ) =
    (H.map (P.minusSingleModelIso F).hom ≫ eP) ≫ _
  rw [← Category.assoc, ← H.map_comp,
    P.minusSingleModelIso_naturality (F := F) Q φ, H.map_comp, Category.assoc, h,
    ← Category.assoc]

/-- The bounded-derived cohomology model is natural in coefficient transformations. -/
@[reassoc]
theorem minusSingleModelCohomologyIso_coefficient_naturality
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (n : ℤ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).map
        (α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ≫
        (P.minusSingleModelCohomologyIso G n).hom =
      (P.minusSingleModelCohomologyIso F n).hom ≫
        homologyMap ((α.mapHomologicalComplex (.up ℤ)).app P.cochainComplex) n := by
  let H := DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n
  let a := α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))
  let b := (DerivedCategory.Minus.Q D).map (α.mapCochainComplexMinus.app P.cochainMinusModel)
  let eF := (DerivedCategory.homologyFunctorFactors D n).hom.app
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
  let eG := (DerivedCategory.homologyFunctorFactors D n).hom.app
    ((G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
  have h : H.map b ≫ eG = eF ≫ homologyMap
      ((α.mapHomologicalComplex (.up ℤ)).app P.cochainComplex) n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.naturality
      ((α.mapHomologicalComplex (.up ℤ)).app P.cochainComplex)
  change H.map a ≫ (H.map (P.minusSingleModelIso G).hom ≫ eG) =
    (H.map (P.minusSingleModelIso F).hom ≫ eF) ≫ _
  rw [← Category.assoc, ← H.map_comp, P.minusSingleModelIso_coefficient_naturality α,
    H.map_comp, Category.assoc, h, ← Category.assoc]

/-- The singleton-to-ordinary reader is natural in the original input map. -/
@[reassoc]
theorem minusSingleReaderIso_naturality {Y : C} (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) (p : ℕ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))).map
        (F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map (singleMinusInputMap f))) ≫
        (Q.minusSingleReaderIso F p).hom =
      (P.minusSingleReaderIso F p).hom ≫ (F.leftDerived p).map f := by
  have hφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  simp only [minusSingleReaderIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [P.minusSingleModelCohomologyIso_naturality_assoc F Q φ (-(p : ℤ)),
    P.coefficientExtendHomologyIso_naturality_assoc F Q φ p,
    ← ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ.hom hφ F p]

/-- The singleton-to-ordinary reader is natural in the coefficient transformation. -/
@[reassoc]
theorem minusSingleReaderIso_coefficient_naturality
    {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (p : ℕ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))).map
        (α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ≫
        (P.minusSingleReaderIso G p).hom =
      (P.minusSingleReaderIso F p).hom ≫ (NatTrans.leftDerived α p).app X := by
  simp only [minusSingleReaderIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [P.minusSingleModelCohomologyIso_coefficient_naturality_assoc F α (-(p : ℤ)),
    P.coefficientExtendHomologyIso_coefficient_naturality_assoc F α p,
    ProjectiveResolution.leftDerived_app_eq α P p]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.ProjectiveResolution
