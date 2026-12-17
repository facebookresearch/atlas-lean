/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveResolutionCoefficientNaturality
public import MathlibExt.Algebra.Homology.Embedding.MapExtendCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionSingleReaderMaps
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionSingleReaderUnit

/-!
# Coefficient maps of the extended ordinary resolution reader

The existing integer extension of a supplied injective resolution computes
ordinary \(R^pF\). The original extension comparison and ordinary reader
are natural in an additive coefficient transformation \(F\to G\). The
proof uses the same natural-index resolution, its actual coefficient map,
and the original zero-extension homology chart.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.InjectiveResolution

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  {X : C} (I : InjectiveResolution X)

/-- **Coefficient square of the integer-extension homology chart.**
The original \(\mathbb N\)-resolution and its \(\mathbb Z\)-extension
give the same coefficient map on cohomology.

Source: derived here. -/
@[reassoc]
theorem coefficientExtendHomologyIso_coefficient_naturality (α : F ⟶ G) (p : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        (I.coefficientExtendHomologyIso G p).hom =
      (I.coefficientExtendHomologyIso F p).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) p := by
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (p : ℤ)
  let t := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
  let tZ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex
  let eF := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app I.cocomplex
  let eG := (G.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app I.cocomplex
  have hn : tZ ≫ eG.inv = eF.inv ≫ HomologicalComplex.extendMap t
      ComplexShape.embeddingUpNat :=
    (Functor.mapHomologicalComplexExtendIso_inv_coefficient_naturality α
      ComplexShape.embeddingUpNat I.cocomplex).symm
  have hm := congrArg H.map hn
  simp only [Functor.map_comp] at hm
  let bF := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f p = (p : ℤ))
  let bG := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
    ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f p = (p : ℤ))
  change H.map tZ ≫ (H.map eG.inv ≫ bG.hom) =
    (H.map eF.inv ≫ bF.hom) ≫ HomologicalComplex.homologyMap t p
  calc
    _ = (H.map tZ ≫ H.map eG.inv) ≫ bG.hom := by simp only [Category.assoc]
    _ = (H.map eF.inv ≫ H.map (HomologicalComplex.extendMap t
        ComplexShape.embeddingUpNat)) ≫ bG.hom := by rw [hm]
    _ = H.map eF.inv ≫ bF.hom ≫ HomologicalComplex.homologyMap t p := by
      rw [Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality]
    _ = _ := by simp only [Category.assoc]

/-- **Coefficient square of the extended ordinary reader.** The
canonical map \(H^p(F(I_{\mathbb Z}))\to R^pF(X)\) commutes with
the same coefficient transformation on both sides.

Source: derived here. -/
@[reassoc]
theorem extendedOrdinaryReader_coefficient_naturality (α : F ⟶ G) (p : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        I.extendedOrdinaryReader G p =
      I.extendedOrdinaryReader F p ≫ (α.rightDerived p).app X := by
  unfold extendedOrdinaryReader
  have hn := I.coefficientExtendHomologyIso_coefficient_naturality α p
  have hr := I.isoRightDerivedObj_inv_coefficient_naturality α p
  calc
    _ = (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        (I.coefficientExtendHomologyIso G p).hom) ≫ (I.isoRightDerivedObj G p).inv := by
      simp only [Category.assoc]
    _ = ((I.coefficientExtendHomologyIso F p).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) p) ≫
          (I.isoRightDerivedObj G p).inv := by rw [hn]
    _ = (I.coefficientExtendHomologyIso F p).hom ≫
        ((I.isoRightDerivedObj F p).inv ≫ (α.rightDerived p).app X) := by
      rw [Category.assoc, ← hr]
    _ = _ := by simp only [Category.assoc]

/-- **Coefficient square of the same bounded-derived model.** The
actual quasi-isomorphism \(X[0]\to I\) and native bounded-model theorem
give the coefficient square before the ordinary indexing comparison.

Source: derived here. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_coefficient_naturality (α : F ⟶ G) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) n ≫
        (I.plusSingleModelCohomologyIso G n).hom =
      (I.plusSingleModelCohomologyIso F n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let bF := F.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n
  let bG := G.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n
  let e := singlePlusInputIso X
  have hm := F.boundedInjectiveModelRightDerivedPlusCohomologyIso_coefficient α I.plusModelUnit n
  have hn := α.rightDerivedFunctorPlus.naturality e.hom
  change HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) n ≫
      (bG.hom ≫ H.map (G.rightDerivedFunctorPlus.map e.hom)) =
    (bF.hom ≫ H.map (F.rightDerivedFunctorPlus.map e.hom)) ≫
      H.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))
  calc
    _ = (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) n ≫
        bG.hom) ≫ H.map (G.rightDerivedFunctorPlus.map e.hom) := by
      simp only [Category.assoc]
    _ = (bF.hom ≫ H.map (α.rightDerivedFunctorPlus.app
        (DerivedCategory.Plus.Q.obj (singlePlusInput X)))) ≫
          H.map (G.rightDerivedFunctorPlus.map e.hom) := by rw [hm]
    _ = bF.hom ≫ H.map (α.rightDerivedFunctorPlus.app
        (DerivedCategory.Plus.Q.obj (singlePlusInput X)) ≫
          G.rightDerivedFunctorPlus.map e.hom) := by
      rw [Category.assoc, ← H.map_comp]
    _ = bF.hom ≫ H.map (F.rightDerivedFunctorPlus.map e.hom ≫
        α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) := by
      rw [← hn]
    _ = _ := by rw [H.map_comp, Category.assoc]

/-- **Coefficient square of the native singleton reader.** The original
resolution reader from \(H^p(F(I_{\mathbb Z}))\) to \(R^pF(X)\) commutes
with \(\alpha\), using its actual resolution-readout characteristic.

Source: derived here. -/
@[reassoc]
theorem nativePlusSingleReader_coefficient_naturality (α : F ⟶ G) (p : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        I.nativePlusSingleReader G p =
      I.nativePlusSingleReader F p ≫ (α.rightDerived p).app X := by
  apply (cancel_mono (I.isoRightDerivedObj G p).hom).mp
  have hF := I.nativePlusSingleReader_resolution_readout F p
  have hG := I.nativePlusSingleReader_resolution_readout G p
  have hc := I.coefficientExtendHomologyIso_coefficient_naturality α p
  have hr := I.isoRightDerivedObj_hom_coefficient_naturality α p
  calc
    _ = HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        (I.coefficientExtendHomologyIso G p).hom := by
      rw [Category.assoc, hG]
    _ = (I.coefficientExtendHomologyIso F p).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) p := hc
    _ = (I.nativePlusSingleReader F p ≫ (I.isoRightDerivedObj F p).hom) ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) p := by
      rw [hF]
    _ = I.nativePlusSingleReader F p ≫
        ((α.rightDerived p).app X ≫ (I.isoRightDerivedObj G p).hom) := by
      rw [Category.assoc, ← hr]
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.InjectiveResolution

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Coefficient naturality of the existing singleton comparison.**
The comparison \(H^p(R^+F(X[0]))\cong R^pF(X)\) uses the same native
resolution and commutes with the actual derived coefficient map.

Source: derived here. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleIso_coefficient_naturality
    (α : F ⟶ G) (p : ℕ) (X : C) :
    (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
        (G.rightDerivedFunctorPlusSingleIso p).hom.app X =
      (F.rightDerivedFunctorPlusSingleIso p).hom.app X ≫ (α.rightDerived p).app X := by
  let I := injectiveResolution X
  apply (cancel_epi (I.plusSingleModelCohomologyIso F (p : ℤ)).hom).mp
  have hm := I.plusSingleModelCohomologyIso_coefficient_naturality α (p : ℤ)
  have hr := I.nativePlusSingleReader_coefficient_naturality α p
  unfold InjectiveResolution.nativePlusSingleReader at hr
  have hs := congrArg (fun k => k ≫ (G.rightDerivedFunctorPlusSingleIso p).hom.app X) hm
  calc
    _ = HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.cochainComplex) (p : ℤ) ≫
        (I.plusSingleModelCohomologyIso G (p : ℤ)).hom ≫
        (G.rightDerivedFunctorPlusSingleIso p).hom.app X := by
      simpa only [Category.assoc] using hs.symm
    _ = (I.plusSingleModelCohomologyIso F (p : ℤ)).hom ≫
        (F.rightDerivedFunctorPlusSingleIso p).hom.app X ≫ (α.rightDerived p).app X := by
      simpa only [Category.assoc] using hr
    _ = _ := by simp only [Category.assoc]

/-- **Inverse ordinary/singleton coefficient square.** The existing
comparison \(R^pF(X)\cong H^p(R^+F(X[0]))\) has the corresponding
coefficient square, obtained from its actual inverse.

Source: derived here. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleComparison_coefficient_naturality
    (α : F ⟶ G) (p : ℕ) (X : C) :
    (α.rightDerived p).app X ≫
        (RightDerivedFunctorPlusSingle.rightDerivedIso G p).hom.app X =
      (RightDerivedFunctorPlusSingle.rightDerivedIso F p).hom.app X ≫
        (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).map
          (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) := by
  have h := rightDerivedFunctorPlusSingleIso_coefficient_naturality α p X
  have ht := congrArg
    (fun k => (RightDerivedFunctorPlusSingle.rightDerivedIso F p).hom.app X ≫ k ≫
      (RightDerivedFunctorPlusSingle.rightDerivedIso G p).hom.app X) h
  simpa only [rightDerivedFunctorPlusSingleIso, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp] using ht.symm

end CategoryTheory.Functor
