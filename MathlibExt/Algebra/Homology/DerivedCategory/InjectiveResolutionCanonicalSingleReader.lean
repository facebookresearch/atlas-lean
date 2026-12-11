/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionSingleReaderMaps
public import MathlibExt.Algebra.Homology.Embedding.InjectiveResolutionReaderCharts

/-!
# Right-derived cohomology through an injective resolution

For an injective resolution I of X and an additive functor F between abelian
categories, the comparison Hᵖ(F(I)) → Hᵖ(R⁺F(X[0])) → RᵖF(X) agrees with the
extension-by-zero homology isomorphism followed by I's resolution comparison.
This holds for every p ≥ 0 and is natural in strict maps of resolutions.
The formulas identify the localization, derived-unit, and homotopy homology
isomorphisms for the chosen resolution.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- The single/resolution isomorphism is the localized augmentation, expressed through the homotopy
quotient. -/
theorem singleHomotopyModelIso_hom :
    I.singleHomotopyModelIso.hom = (DerivedCategory.Plus.ι (C := C)).preimage
      ((DerivedCategory.singleFunctorIsoCompQh C 0).hom.app X ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map I.ι')) := by
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  simp only [singleHomotopyModelIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Functor.map_comp, singlePlusInputIso_inv, Functor.map_preimage]
  change (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X ≫ DerivedCategory.Q.map I.ι' ≫
      (DerivedCategory.quotientCompQhIso C).inv.app I.cochainComplex = _
  rw [DerivedCategory.singleFunctorIsoCompQ_hom_app, Category.id_comp,
    DerivedCategory.singleFunctorIsoCompQh_hom_quotient_factor,
    DerivedCategory.quotientCompQhIso_inv_naturality]

/-- For every p ≥ 0, the singleton comparison factors through the chosen injective resolution, its
unit, and extension homology. -/
theorem _root_.CategoryTheory.Functor.rightDerivedFunctorPlusSingleIso_hom_canonical_constructor (p : ℕ) :
    (F.rightDerivedFunctorPlusSingleIso p).hom.app X =
      (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
          (F.rightDerivedFunctorPlus.map (injectiveResolution X).singleHomotopyModelIso.hom) ≫
        (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
          (inv (F.rightDerivedFunctorPlusUnith.app (injectiveResolution X).homotopyPlusModel)) ≫
        (DerivedCategory.homologyFunctorFactorsh D (p : ℤ)).hom.app
          ((HomotopyCategory.quotient D (.up ℤ)).obj
            ((F.mapHomologicalComplex (.up ℤ)).obj (injectiveResolution X).cochainComplex)) ≫
        (HomotopyCategory.homologyFunctor D (.up ℤ) (p : ℤ)).map
          ((F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).inv.app
            ((HomotopyCategory.quotient C (.up ℕ)).obj (injectiveResolution X).cocomplex)) ≫
        (HomotopyCategory.extendHomologyFunctorIso ComplexShape.embeddingUpNat p (p : ℤ) rfl).hom.app
          ((F.mapHomotopyCategory (.up ℕ)).obj
            ((HomotopyCategory.quotient C (.up ℕ)).obj (injectiveResolution X).cocomplex)) := by
  unfold Functor.rightDerivedFunctorPlusSingleIso
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, asIso_inv, NatIso.isIso_inv_app]
  change (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
      (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.ι (C := C)).preimage
        (𝟙 _ ≫ (DerivedCategory.singleFunctorIsoCompQh C 0).hom.app X ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map (injectiveResolution X).ι') ≫
          DerivedCategory.Qh.map (𝟙 _) ≫ 𝟙 _))) ≫
    (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
      (inv (F.rightDerivedFunctorPlusUnith.app (injectiveResolution X).homotopyPlusModel)) ≫
    (DerivedCategory.homologyFunctor D (p : ℤ)).map (𝟙 _) ≫
    (DerivedCategory.homologyFunctorFactorsh D (p : ℤ)).hom.app
      ((HomotopyCategory.quotient D (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj (injectiveResolution X).cochainComplex)) ≫
    (HomotopyCategory.homologyFunctor D (.up ℤ) (p : ℤ)).map (𝟙 _) ≫
    (HomotopyCategory.homologyFunctor D (.up ℤ) (p : ℤ)).map
      ((F.mapHomotopyCategory (.up ℤ)).map (𝟙 _)) ≫
    (HomotopyCategory.homologyFunctor D (.up ℤ) (p : ℤ)).map
      ((F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).inv.app
        ((HomotopyCategory.quotient C (.up ℕ)).obj (injectiveResolution X).cocomplex)) ≫
    (HomotopyCategory.extendHomologyFunctorIso ComplexShape.embeddingUpNat p (p : ℤ) rfl).hom.app
      ((F.mapHomotopyCategory (.up ℕ)).obj
        ((HomotopyCategory.quotient C (.up ℕ)).obj (injectiveResolution X).cocomplex)) = _
  rw [singleHomotopyModelIso_hom]
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]

/-- The comparison of the chosen injective resolution with itself is the identity in the homotopy
category. -/
theorem chosenResolution_iso_hom : (injectiveResolution X).iso.hom = 𝟙 _ := by
  change (HomotopyCategory.quotient C (.up ℕ)).map
    (InjectiveResolution.desc (𝟙 X) (injectiveResolution X) (injectiveResolution X)) = 𝟙 _
  simpa only [Functor.map_id] using HomotopyCategory.eq_of_homotopy
    (InjectiveResolution.descIdHomotopy X (injectiveResolution X))

/-- For the chosen resolution, the ordinary right-derived comparison equals the homotopy homology
isomorphism. -/
theorem chosenResolution_isoRightDerivedObj_hom (p : ℕ) :
    ((injectiveResolution X).isoRightDerivedObj F p).hom =
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) p).hom.app
        ((F.mapHomologicalComplex (.up ℕ)).obj (injectiveResolution X).cocomplex) := by
  simp only [InjectiveResolution.isoRightDerivedObj,
    InjectiveResolution.isoRightDerivedToHomotopyCategoryObj, Iso.trans_hom, Functor.mapIso_hom,
    chosenResolution_iso_hom, Functor.map_id, Category.id_comp,
    Functor.mapHomotopyCategoryFactors_hom_app]

/-- The inverse ordinary right-derived comparison is the inverse homotopy homology isomorphism. -/
theorem chosenResolution_isoRightDerivedObj_inv (p : ℕ) :
    ((injectiveResolution X).isoRightDerivedObj F p).inv =
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) p).inv.app
        ((F.mapHomologicalComplex (.up ℕ)).obj (injectiveResolution X).cocomplex) := by
  apply (cancel_mono ((injectiveResolution X).isoRightDerivedObj F p).hom).1
  rw [Iso.inv_hom_id, chosenResolution_isoRightDerivedObj_hom, Iso.inv_hom_id_app]

/-- The bounded-derived and ordinary comparisons agree on the chosen injective resolution. -/
theorem chosenResolution_nativePlusSingleReader_eq_extendedOrdinary (p : ℕ) :
    (injectiveResolution X).nativePlusSingleReader F p =
      (injectiveResolution X).extendedOrdinaryReader F p := by
  let I₀ := injectiveResolution X
  rw [nativePlusSingleReader, plusSingleModelCohomologyIso_hom,
    Functor.rightDerivedFunctorPlusSingleIso_hom_canonical_constructor]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, plusSingleModelIso_homotopyUnit]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, IsIso.hom_inv_id, Functor.map_id, Category.id_comp]
  change (DerivedCategory.homologyFunctorFactors D (p : ℤ)).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj I₀.cochainComplex) ≫
    (DerivedCategory.homologyFunctor D (p : ℤ)).map
      ((DerivedCategory.quotientCompQhIso D).inv.app
        ((F.mapHomologicalComplex (.up ℤ)).obj I₀.cochainComplex)) ≫
    (DerivedCategory.homologyFunctorFactorsh D (p : ℤ)).hom.app
      ((HomotopyCategory.quotient D (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj I₀.cochainComplex)) ≫
    (HomotopyCategory.homologyFunctor D (.up ℤ) (p : ℤ)).map
      ((F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).inv.app
        ((HomotopyCategory.quotient C (.up ℕ)).obj I₀.cocomplex)) ≫
    (HomotopyCategory.extendHomologyFunctorIso ComplexShape.embeddingUpNat p (p : ℤ) rfl).hom.app
      ((F.mapHomotopyCategory (.up ℕ)).obj ((HomotopyCategory.quotient C (.up ℕ)).obj I₀.cocomplex)) = _
  rw [DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc, Functor.mapHomotopyCategoryExtendIso_inv_app]
  rw [← (HomotopyCategory.homologyFunctorFactors D (.up ℤ) (p : ℤ)).inv.naturality_assoc]
  rw [HomotopyCategory.extendHomologyFunctorIso_hom_factor]
  simp only [extendedOrdinaryReader, coefficientExtendHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_inv, chosenResolution_isoRightDerivedObj_inv, Category.assoc]

/-- The bounded-derived and ordinary comparisons agree on every injective resolution. -/
theorem nativePlusSingleReader_eq_extendedOrdinary (p : ℕ) :
    I.nativePlusSingleReader F p = I.extendedOrdinaryReader F p := by
  have hp := nativePlusSingleReader_naturality I F (injectiveResolution X) (𝟙 X) I.toChosenResolution p
  have ho := extendedOrdinaryReader_naturality I F (injectiveResolution X) (𝟙 X) I.toChosenResolution p
  simp only [Functor.map_id, Category.comp_id] at hp ho
  calc
    I.nativePlusSingleReader F p =
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.toChosenResolution.hom') (p : ℤ) ≫
          (injectiveResolution X).nativePlusSingleReader F p := hp.symm
    _ = homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.toChosenResolution.hom') (p : ℤ) ≫
          (injectiveResolution X).extendedOrdinaryReader F p := by
        rw [chosenResolution_nativePlusSingleReader_eq_extendedOrdinary]
    _ = I.extendedOrdinaryReader F p := ho

/-- The comparison through Hᵖ(R⁺F(X[0])) equals extension homology followed by the resolution
comparison. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_comp_nativeSingle (p : ℕ) :
    (I.plusSingleModelCohomologyIso F (p : ℤ)).hom ≫
        (F.rightDerivedFunctorPlusSingleIso p).hom.app X =
      (I.coefficientExtendHomologyIso F p).hom ≫ (I.isoRightDerivedObj F p).inv :=
  nativePlusSingleReader_eq_extendedOrdinary I F p

end CategoryTheory.InjectiveResolution
