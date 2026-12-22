/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExtTest.Algebra.Homology.DerivedCategory.LeftDerivedMinusTensorSixTests

/-!
# A noninvertible change of tensor coefficients

Reduction from ZMod 6 to ZMod 3 changes the tensor coefficient functor.
An independently formed degree-one class in the target reads one.
The actual derived coefficient map and the actual singleton counit
preserve the original unit, and a following scalar-two map reads two.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.DerivedCategory.LeftSingletonTensorSix

attribute [local instance] instDerivedCategory instTensorPreservesFiniteColimits

abbrev W : C := ModuleCat.of ℤ (ZMod 3)
abbrev G : C ⥤ C := BF.obj W
abbrev N := (G.mapHomologicalComplex (.down ℕ)).obj P.complex

def quotientRing : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
def quotientCoefficient : V ⟶ W := ModuleCat.ofHom (quotientRing.toAddMonoidHom.toIntLinearMap)
def coefficientChange : F ⟶ G := BF.map quotientCoefficient

theorem quotientCoefficient_one : quotientCoefficient (1 : ZMod 6) = 1 := by
  change quotientRing 1 = 1
  exact map_one quotientRing

theorem quotientCoefficient_three : quotientCoefficient (3 : ZMod 6) = 0 := by decide
theorem three_source_ne_zero : (3 : ZMod 6) ≠ 0 := by decide

theorem target_d_one : N.d 1 0 = 0 := by
  change G.map (P.complex.d 1 0) = 0
  rw [resolution_d]
  change G.map ((6 : ℤ) • 𝟙 M) = 0
  rw [Functor.map_zsmul, Functor.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (6 : ℤ) • t = 0
  apply (TensorProduct.rid ℤ (ZMod 3)).injective
  simp only [map_zsmul, map_zero, zsmul_eq_mul]
  rw [show (6 : ZMod 3) = 0 by decide, zero_mul]

theorem target_d_two : N.d 2 1 = 0 := by
  change G.map (P.complex.d 2 1) = 0
  rw [ProjectiveResolution.presentationComplex_d_succ presentation 0, Functor.map_zero]

def targetRawOneMap : M ⟶ N.X 1 := ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 3) ℤ 1)
def targetOneClassMap : M ⟶ N.homology 1 :=
  N.liftCycles targetRawOneMap 0 rfl (by rw [target_d_one, comp_zero]) ≫ N.homologyπ 1
def targetOneClass : N.homology 1 := targetOneClassMap (1 : ℤ)

def targetOneTermReader : N.X 1 ⟶ W := ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 3)).toLinearMap)
def targetOneClassReader : N.homology 1 ⟶ W :=
  N.homologyι 1 ≫ N.descOpcycles targetOneTermReader 2 rfl (by rw [target_d_two, zero_comp])

theorem targetOneClassMap_reader :
    targetOneClassMap ≫ targetOneClassReader = targetRawOneMap ≫ targetOneTermReader := by
  simp only [targetOneClassMap, targetOneClassReader, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.p_descOpcycles]

theorem targetOneClass_read : targetOneClassReader targetOneClass = 1 := by
  change (targetOneClassMap ≫ targetOneClassReader) (1 : ℤ) = 1
  rw [targetOneClassMap_reader]
  change (TensorProduct.rid ℤ (ZMod 3)) ((1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simp only [TensorProduct.rid_tmul, one_smul]

def coefficientComplexMap : K ⟶ N :=
  (coefficientChange.mapHomologicalComplex (.down ℕ)).app P.complex

theorem rawOneMap_change : rawOneMap ≫ coefficientComplexMap.f 1 = targetRawOneMap := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change quotientCoefficient (1 : ZMod 6) ⊗ₜ[ℤ] z = (1 : ZMod 3) ⊗ₜ[ℤ] z
  rw [quotientCoefficient_one]

theorem oneClassMap_change :
    oneClassMap ≫ homologyMap coefficientComplexMap 1 = targetOneClassMap := by
  have h : K.liftCycles rawOneMap 0 rfl (by rw [tensor_d_one, comp_zero]) ≫
      cyclesMap coefficientComplexMap 1 =
    N.liftCycles targetRawOneMap 0 rfl (by rw [target_d_one, comp_zero]) := by
    apply (cancel_mono (N.iCycles 1)).1
    simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i] using rawOneMap_change
  simp only [oneClassMap, targetOneClassMap, Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, h]

def targetSingletonReader : (G.leftDerivedFunctorMinusSingleHomology 1).obj V ⟶ N.homology 1 :=
  ((G.leftDerivedFunctorMinusSingleIso 1).app V).hom ≫ (P.isoLeftDerivedObj G 1).hom
def targetOneDetector := targetSingletonReader ≫ targetOneClassReader
def derivedCoefficientChange (p : ℕ) := (coefficientChange.leftDerivedFunctorMinusSingleHomology p).app V

theorem targetSingletonReader_change :
    derivedCoefficientChange 1 ≫ targetSingletonReader =
      singletonReader 1 ≫ homologyMap coefficientComplexMap 1 := by
  have h : derivedCoefficientChange 1 ≫ ((G.leftDerivedFunctorMinusSingleIso 1).app V).hom =
      ((F.leftDerivedFunctorMinusSingleIso 1).app V).hom ≫
        (NatTrans.leftDerived coefficientChange 1).app V :=
    NatTrans.congr_app (coefficientChange.leftDerivedFunctorMinusSingleIso_naturality 1) V
  have hP : (NatTrans.leftDerived coefficientChange 1).app V ≫ (P.isoLeftDerivedObj G 1).hom =
      (P.isoLeftDerivedObj F 1).hom ≫ homologyMap coefficientComplexMap 1 := by
    rw [ProjectiveResolution.leftDerived_app_eq coefficientChange P 1]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold targetSingletonReader singletonReader
  rw [← Category.assoc, h, Category.assoc, hP]
  simp only [Category.assoc]

theorem coefficientChange_one_read :
    targetOneDetector (derivedCoefficientChange 1 singletonOneClass) = 1 := by
  have hR : targetSingletonReader (derivedCoefficientChange 1 singletonOneClass) =
      (homologyMap coefficientComplexMap 1) (singletonReader 1 singletonOneClass) :=
    congrArg (fun f => f singletonOneClass) targetSingletonReader_change
  have hC : (homologyMap coefficientComplexMap 1) oneClass = targetOneClass :=
    congrArg (fun f : M ⟶ N.homology 1 => f (1 : ℤ)) oneClassMap_change
  change targetOneClassReader (targetSingletonReader (derivedCoefficientChange 1 singletonOneClass)) = 1
  rw [hR, singletonOneClass_reader, hC, targetOneClass_read]

theorem coefficientChange_one_ne_zero : derivedCoefficientChange 1 singletonOneClass ≠ 0 := by
  intro h
  have hz : (1 : ZMod 3) = 0 := by rw [← coefficientChange_one_read, h, map_zero]
  exact (by decide : (1 : ZMod 3) ≠ 0) hz

def targetProductReader : G.obj V ⟶ W :=
  ModuleCat.ofHom (TensorProduct.map (LinearMap.id : ZMod 3 →ₗ[ℤ] ZMod 3) quotientCoefficient.hom) ≫
    ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 3))
def targetCounitDetector := G.leftDerivedFunctorMinusSingleCounit.app V ≫ targetProductReader

theorem productReader_change : coefficientChange.app V ≫ targetProductReader =
    productReader ≫ quotientCoefficient := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change quotientRing x * quotientRing y = quotientRing (x * y)
  exact (map_mul quotientRing x y).symm

theorem counitDetector_change : derivedCoefficientChange 0 ≫ targetCounitDetector =
    counitDetector ≫ quotientCoefficient := by
  have h : derivedCoefficientChange 0 ≫ G.leftDerivedFunctorMinusSingleCounit.app V =
      F.leftDerivedFunctorMinusSingleCounit.app V ≫ coefficientChange.app V :=
    NatTrans.congr_app coefficientChange.leftDerivedFunctorMinusSingleCounit_naturality V
  unfold targetCounitDetector counitDetector
  rw [← Category.assoc, h, Category.assoc, productReader_change, ← Category.assoc]

theorem coefficientChange_counit_read : targetCounitDetector
    (derivedCoefficientChange 0 singletonZeroClass) = 1 := by
  change (derivedCoefficientChange 0 ≫ targetCounitDetector) singletonZeroClass = 1
  rw [counitDetector_change]
  change quotientCoefficient (counitDetector singletonZeroClass) = 1
  rw [singletonZeroClass_counit_read, quotientCoefficient_one]

def targetCoefficientTwo : G ⟶ G := (2 : ℤ) • 𝟙 G
def changeThenTwo : F ⟶ G := coefficientChange ≫ targetCoefficientTwo

theorem targetCounitDetector_two :
    (targetCoefficientTwo.leftDerivedFunctorMinusSingleHomology 0).app V ≫ targetCounitDetector =
      (2 : ℤ) • targetCounitDetector := by
  have h := NatTrans.congr_app targetCoefficientTwo.leftDerivedFunctorMinusSingleCounit_naturality V
  unfold targetCounitDetector
  rw [← Category.assoc, h, Category.assoc]
  simp only [targetCoefficientTwo, NatTrans.app_zsmul, NatTrans.id_app,
    zsmul_comp, comp_zsmul, Category.id_comp]

theorem changeThenTwo_counit_read : targetCounitDetector
    ((changeThenTwo.leftDerivedFunctorMinusSingleHomology 0).app V singletonZeroClass) = 2 := by
  change ((changeThenTwo.leftDerivedFunctorMinusSingleHomology 0).app V ≫ targetCounitDetector)
    singletonZeroClass = 2
  rw [changeThenTwo, NatTrans.leftDerivedFunctorMinusSingleHomology_comp, NatTrans.comp_app,
    Category.assoc, targetCounitDetector_two, comp_zsmul, counitDetector_change]
  change (2 : ℤ) • quotientCoefficient (counitDetector singletonZeroClass) = 2
  rw [singletonZeroClass_counit_read, quotientCoefficient_one]
  decide

theorem changeThenTwo_counit_not_identity : targetCounitDetector
    ((changeThenTwo.leftDerivedFunctorMinusSingleHomology 0).app V singletonZeroClass) ≠ 1 := by
  rw [changeThenTwo_counit_read]
  decide

end MathlibExtTest.DerivedCategory.LeftSingletonTensorSix
