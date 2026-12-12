/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExtTest.Algebra.Homology.DerivedCategory.LeftDerivedMinusTensorSix

/-!
# Nonzero singleton coefficient and counit regression

The two tensor unit classes read one before and after the bounded-above
comparison. Actual coefficient and input maps of scalar two read two,
and both composites read four. The degree-zero counit is decoded by
multiplication on `ZMod 6 ⊗[ℤ] ZMod 6`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace MathlibExtTest.DerivedCategory.LeftSingletonTensorSix

attribute [local instance] instDerivedCategory instTensorPreservesFiniteColimits

def derivedCoefficientTwo (p : ℕ) := (coefficientTwo.leftDerivedFunctorMinusSingleHomology p).app V
def derivedSourceTwo (p : ℕ) := (F.leftDerivedFunctorMinusSingleHomology p).map sourceTwo

theorem singletonReader_coefficient (p : ℕ) :
    derivedCoefficientTwo p ≫ singletonReader p = singletonReader p ≫ (2 : ℤ) • 𝟙 (K.homology p) := by
  have h : derivedCoefficientTwo p ≫ ((F.leftDerivedFunctorMinusSingleIso p).app V).hom =
      ((F.leftDerivedFunctorMinusSingleIso p).app V).hom ≫ (NatTrans.leftDerived coefficientTwo p).app V :=
    NatTrans.congr_app (coefficientTwo.leftDerivedFunctorMinusSingleIso_naturality p) V
  have hP : (NatTrans.leftDerived coefficientTwo p).app V ≫ (P.isoLeftDerivedObj F p).hom =
      (P.isoLeftDerivedObj F p).hom ≫
        HomologicalComplex.homologyMap ((coefficientTwo.mapHomologicalComplex (.down ℕ)).app P.complex) p := by
    rw [ProjectiveResolution.leftDerived_app_eq coefficientTwo P p]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold singletonReader
  rw [← Category.assoc, h, Category.assoc, hP, coefficientTwo_complex, homology_two]
  simp only [Category.assoc]

theorem singletonReader_source (p : ℕ) :
    derivedSourceTwo p ≫ singletonReader p = singletonReader p ≫ (2 : ℤ) • 𝟙 (K.homology p) := by
  have h : derivedSourceTwo p ≫ ((F.leftDerivedFunctorMinusSingleIso p).app V).hom =
      ((F.leftDerivedFunctorMinusSingleIso p).app V).hom ≫ (F.leftDerived p).map sourceTwo :=
    (F.leftDerivedFunctorMinusSingleIso p).hom.naturality sourceTwo
  have hφ : resolutionTwo.hom.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ sourceTwo := by
    simpa only [ChainComplex.single₀_map_f_zero] using resolutionTwo.hom_f_zero_comp_π_f_zero
  have hP : (F.leftDerived p).map sourceTwo ≫ (P.isoLeftDerivedObj F p).hom =
      (P.isoLeftDerivedObj F p).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map resolutionTwo.hom) p :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality sourceTwo P P resolutionTwo.hom hφ F p
  unfold singletonReader
  rw [← Category.assoc, h, Category.assoc, hP, resolutionTwo_complex, homology_two]
  simp only [Category.assoc]

theorem singletonZeroClass_reader : singletonReader 0 singletonZeroClass = zeroClass := by
  change (resolutionClassMap 0 ≫ singletonReader 0) zeroClass = zeroClass
  rw [resolutionClassMap_reader]
  rfl

theorem singletonOneClass_reader : singletonReader 1 singletonOneClass = oneClass := by
  change (resolutionClassMap 1 ≫ singletonReader 1) oneClass = oneClass
  rw [resolutionClassMap_reader]
  rfl

theorem singletonZeroClass_read : zeroDetector singletonZeroClass = 1 := by
  change zeroClassReader (singletonReader 0 singletonZeroClass) = 1
  rw [singletonZeroClass_reader, zeroClass_read]

theorem singletonOneClass_read : oneDetector singletonOneClass = 1 := by
  change oneClassReader (singletonReader 1 singletonOneClass) = 1
  rw [singletonOneClass_reader, oneClass_read]

theorem singletonZeroClass_ne_zero : singletonZeroClass ≠ 0 := by
  intro h
  have hz : (1 : ZMod 6) = 0 := by rw [← singletonZeroClass_read, h, map_zero]
  exact (by decide : (1 : ZMod 6) ≠ 0) hz

theorem singletonOneClass_ne_zero : singletonOneClass ≠ 0 := by
  intro h
  have hz : (1 : ZMod 6) = 0 := by rw [← singletonOneClass_read, h, map_zero]
  exact (by decide : (1 : ZMod 6) ≠ 0) hz

theorem singletonOneClass_wrong_sign : oneDetector singletonOneClass ≠ 5 := by
  rw [singletonOneClass_read]
  decide

theorem oneDetector_coefficient : derivedCoefficientTwo 1 ≫ oneDetector = (2 : ℤ) • oneDetector := by
  unfold oneDetector
  rw [← Category.assoc, singletonReader_coefficient, Category.assoc]
  simp only [zsmul_comp, comp_zsmul, Category.id_comp]

theorem oneDetector_source : derivedSourceTwo 1 ≫ oneDetector = (2 : ℤ) • oneDetector := by
  unfold oneDetector
  rw [← Category.assoc, singletonReader_source, Category.assoc]
  simp only [zsmul_comp, comp_zsmul, Category.id_comp]

theorem coefficientTwo_one_read : oneDetector (derivedCoefficientTwo 1 singletonOneClass) = 2 := by
  change (derivedCoefficientTwo 1 ≫ oneDetector) singletonOneClass = 2
  rw [oneDetector_coefficient]
  change (2 : ℤ) • oneDetector singletonOneClass = 2
  rw [singletonOneClass_read]
  decide

theorem sourceTwo_one_read : oneDetector (derivedSourceTwo 1 singletonOneClass) = 2 := by
  change (derivedSourceTwo 1 ≫ oneDetector) singletonOneClass = 2
  rw [oneDetector_source]
  change (2 : ℤ) • oneDetector singletonOneClass = 2
  rw [singletonOneClass_read]
  decide

theorem sourceAfterCoefficient_one_read :
    oneDetector (derivedSourceTwo 1 (derivedCoefficientTwo 1 singletonOneClass)) = 4 := by
  change (derivedCoefficientTwo 1 ≫ derivedSourceTwo 1 ≫ oneDetector) singletonOneClass = 4
  rw [oneDetector_source, comp_zsmul, oneDetector_coefficient]
  change (2 : ℤ) • ((2 : ℤ) • oneDetector singletonOneClass) = 4
  rw [singletonOneClass_read]
  decide

theorem coefficientAfterSource_one_read :
    oneDetector (derivedCoefficientTwo 1 (derivedSourceTwo 1 singletonOneClass)) = 4 := by
  change (derivedSourceTwo 1 ≫ derivedCoefficientTwo 1 ≫ oneDetector) singletonOneClass = 4
  rw [oneDetector_coefficient, comp_zsmul, oneDetector_source]
  change (2 : ℤ) • ((2 : ℤ) • oneDetector singletonOneClass) = 4
  rw [singletonOneClass_read]
  decide

theorem resolutionClassMap_counit :
    resolutionClassMap 0 ≫ F.leftDerivedFunctorMinusSingleCounit.app V =
      K.homologyι 0 ≫ P.fromLeftDerivedZero' F := by
  simpa only [resolutionClassMap, Category.assoc,
    ProjectiveResolution.minusResolutionCohomologyClassMap_counit,
    ProjectiveResolution.actualSingleCounitReadout, Iso.inv_hom_id_assoc, Category.id_comp] using
    (rfl : (ChainComplex.isoHomologyι₀ K).hom ≫ P.fromLeftDerivedZero' F =
      K.homologyι 0 ≫ P.fromLeftDerivedZero' F)

@[reassoc]
theorem zeroClassMap_counit :
    zeroClassMap ≫ resolutionClassMap 0 ≫ F.leftDerivedFunctorMinusSingleCounit.app V =
      rawZeroMap ≫ F.map (P.π.f 0) := by
  rw [resolutionClassMap_counit]
  simp only [zeroClassMap, Category.assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.liftCycles_i_assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']

theorem singletonZeroClass_counit_read : counitDetector singletonZeroClass = 1 := by
  change (zeroClassMap ≫ resolutionClassMap 0 ≫ F.leftDerivedFunctorMinusSingleCounit.app V ≫
    productReader) (1 : ℤ) = 1
  rw [zeroClassMap_counit_assoc, resolution_augmentation]
  change (LinearMap.mul' ℤ (ZMod 6)) ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ZMod 6)) = 1
  simp only [LinearMap.mul'_apply, one_mul]

theorem counitDetector_coefficient :
    derivedCoefficientTwo 0 ≫ counitDetector = (2 : ℤ) • counitDetector := by
  have h : derivedCoefficientTwo 0 ≫ F.leftDerivedFunctorMinusSingleCounit.app V =
      F.leftDerivedFunctorMinusSingleCounit.app V ≫ coefficientTwo.app V :=
    NatTrans.congr_app coefficientTwo.leftDerivedFunctorMinusSingleCounit_naturality V
  unfold counitDetector
  rw [← Category.assoc, h, Category.assoc, coefficientTwo_eq, NatTrans.app_zsmul, NatTrans.id_app]
  simp only [zsmul_comp, comp_zsmul, Category.id_comp]

theorem counitDetector_source : derivedSourceTwo 0 ≫ counitDetector = (2 : ℤ) • counitDetector := by
  have h : derivedSourceTwo 0 ≫ F.leftDerivedFunctorMinusSingleCounit.app V =
      F.leftDerivedFunctorMinusSingleCounit.app V ≫ F.map sourceTwo :=
    F.leftDerivedFunctorMinusSingleCounit.naturality sourceTwo
  unfold counitDetector
  rw [← Category.assoc, h, Category.assoc, sourceTwo, Functor.map_zsmul, Functor.map_id]
  simp only [zsmul_comp, comp_zsmul, Category.id_comp]

theorem coefficientTwo_counit_read :
    counitDetector (derivedCoefficientTwo 0 singletonZeroClass) = 2 := by
  change (derivedCoefficientTwo 0 ≫ counitDetector) singletonZeroClass = 2
  rw [counitDetector_coefficient]
  change (2 : ℤ) • counitDetector singletonZeroClass = 2
  rw [singletonZeroClass_counit_read]
  decide

theorem sourceTwo_counit_read : counitDetector (derivedSourceTwo 0 singletonZeroClass) = 2 := by
  change (derivedSourceTwo 0 ≫ counitDetector) singletonZeroClass = 2
  rw [counitDetector_source]
  change (2 : ℤ) • counitDetector singletonZeroClass = 2
  rw [singletonZeroClass_counit_read]
  decide

def ordinaryOneClass := ((F.leftDerivedFunctorMinusSingleIso 1).app V).hom singletonOneClass

theorem ordinaryOneClass_read : ((P.isoLeftDerivedObj F 1).hom ≫ oneClassReader) ordinaryOneClass = 1 :=
  singletonOneClass_read

theorem ordinaryOneClass_ne_zero : ordinaryOneClass ≠ 0 := by
  intro h
  have hz : (1 : ZMod 6) = 0 := by rw [← ordinaryOneClass_read, h, map_zero]
  exact (by decide : (1 : ZMod 6) ≠ 0) hz

end MathlibExtTest.DerivedCategory.LeftSingletonTensorSix
