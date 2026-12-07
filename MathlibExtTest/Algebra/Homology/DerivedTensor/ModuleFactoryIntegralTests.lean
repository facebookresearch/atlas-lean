/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.PrincipalTor
import MathlibExt.Algebra.Homology.DerivedTensor.ModuleModelComparison
import MathlibExt.Algebra.Homology.DerivedTensor.BoundedProjectiveComputation
import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactoryTor
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Lean.Elab.Tactic.Omega

/-!
# The earned module tensor factory on nonflat integral modules

The module factory needs native projective resolutions, not a global unbounded K-flat
replacement functor. Its H⁻¹ on ℤ/2ℤ and ℤ/4ℤ contains the actual class detected by 2 modulo 4.
The class is obtained from the proved principal annihilator comparison and its actual
projective-resolution computation. Both modules are proved nonflat. Multiplication by two
is a nonzero coefficient map which kills the actual class, as proved using coefficient
naturality. When an unbounded model is supplied, the actual comparison transports the same
class into that model without assuming a nonzero class or a desired comparison isomorphism.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite

namespace MathlibExtTest.DerivedTensor.ModuleFactoryIntegral

private abbrev S := ℤᵐᵒᵖ
private abbrev C := ModuleCat.{0} S
private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev Y : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private abbrev X : C :=
  letI : Module S (ZMod 4)ᵐᵒᵖ := Module.compHom _ (Int.castRingHom (ZMod 4)).op
  ModuleCat.of S (ZMod 4)ᵐᵒᵖ

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private abbrev Q := ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular

private def oneU : U := ULift.up (op (1 : ℤ))
private abbrev YConcrete : C := ModuleCat.of S
  (U ⧸ ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2)
private def quotientIso : Y ≅ YConcrete := ModuleCat.RegularElement.quotientIsoRange ℤ 2
private def quotientOne : YConcrete := Submodule.Quotient.mk oneU

private theorem quotientOne_ne_zero : quotientOne ≠ 0 := by
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero
    (ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2)).mp h
  obtain ⟨r, hr⟩ :=
    (ModuleCat.RegularElement.mem_principalRightIdeal_iff.{0, 0} ℤ 2 oneU).mp hm
  change (2 : ℤ) * r = 1 at hr
  omega

private theorem quotientOne_killed : (op (2 : ℤ) : S) • quotientOne = 0 := by
  change (Submodule.Quotient.mk ((op (2 : ℤ) : S) • oneU) :
    U ⧸ ModuleCat.RegularElement.principalRightIdeal.{0, 0} ℤ 2) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (ModuleCat.RegularElement.mem_principalRightIdeal_iff ℤ 2 _).mpr
  exact ⟨1, by simp [oneU]⟩

private theorem quotient_not_flat : ¬ Module.Flat S Y := by
  intro h
  letI : Module.Flat S Y := h
  have hr : IsRegular (op (2 : ℤ) : S) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (2 : ℤ) : S) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (2 : ℤ) : S) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := Y) hr
  let y : Y := quotientIso.inv.hom quotientOne
  have hy : (op (2 : ℤ) : S) • y = 0 := by
    change (op (2 : ℤ) : S) • quotientIso.inv.hom quotientOne = 0
    rw [← map_smul, quotientOne_killed, map_zero]
  have hzero : y = 0 := hi (hy.trans (smul_zero _).symm)
  have hq := congrArg quotientIso.hom.hom hzero
  rw [ModuleCat.hom_inv_apply, map_zero] at hq
  exact quotientOne_ne_zero hq

private theorem coefficient_not_flat : ¬ Module.Flat S X := by
  intro h
  letI : Module.Flat S X := h
  have hr : IsRegular (op (4 : ℤ) : S) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (4 : ℤ) : S) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (4 : ℤ) : S) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := X) hr
  have hz : (op (4 : ℤ) : S) • (op (1 : ZMod 4) : X) =
      (op (4 : ℤ) : S) • (0 : X) := by
    apply MulOpposite.unop_injective
    decide
  exact (by decide : (1 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop (hi hz))

private def twoX : X := op (2 : ZMod 4)
private theorem twoX_ne_zero : twoX ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop h)

private theorem two_twoX : (op (2 : ℤ) : S) • twoX = 0 := by
  apply MulOpposite.unop_injective
  decide

private def actualKernelClass : ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  ⟨twoX, two_twoX⟩

private theorem actualKernelClass_ne_zero : actualKernelClass ≠ 0 := by
  intro h
  exact twoX_ne_zero (congrArg Subtype.val h)

private def coefficientStep : X ⟶ X := (op (2 : ℤ) : S) • (𝟙 X)

example : ¬ Module.Flat S Y := quotient_not_flat

example : ¬ Module.Flat S X := coefficient_not_flat

example : (coefficientStep.hom (op (1 : ZMod 4)) : X) ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop h)

section Factory

variable [HasDerivedCategory C]

private abbrev FactoryTorOne := (ModuleCat.DerivedTensor.moduleFactoryHomology S Y 1).obj X

private def computation : FactoryTorOne ≅
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  (ModuleCat.DerivedTensor.Principal.factoryTorOneNatIso ℤ 2 twoRegular).app X

private def factoryXi : FactoryTorOne := computation.inv.hom actualKernelClass

private theorem computation_factoryXi : computation.hom.hom factoryXi = actualKernelClass :=
  ModuleCat.hom_inv_apply computation actualKernelClass

private theorem factoryXi_ne_zero : factoryXi ≠ 0 := by
  intro h
  have hc := congrArg computation.hom.hom h
  rw [map_zero] at hc
  exact actualKernelClass_ne_zero (computation_factoryXi.symm.trans hc)

private def detector : FactoryTorOne ⟶ X :=
  computation.hom ≫ ModuleCat.DerivedTensor.Principal.annihilatorι ℤ 2 X

private theorem detector_factoryXi : detector.hom factoryXi = twoX :=
  congrArg Subtype.val computation_factoryXi

private theorem coefficientStep_kills_factoryXi :
    ((ModuleCat.DerivedTensor.moduleFactoryHomology S Y 1).map coefficientStep).hom
      factoryXi = 0 := by
  have hi : Function.Injective computation.hom.hom :=
    (ModuleCat.mono_iff_injective computation.hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom
    ((ModuleCat.DerivedTensor.Principal.factoryTorOneNatIso ℤ 2 twoRegular).hom.
      naturality coefficientStep) factoryXi
  change computation.hom.hom
      (((ModuleCat.DerivedTensor.moduleFactoryHomology S Y 1).map coefficientStep).hom
        factoryXi) =
    (ModuleCat.DerivedTensor.Principal.annihilatorMap ℤ 2 coefficientStep).hom
      (computation.hom.hom factoryXi) at h
  have hk : (ModuleCat.DerivedTensor.Principal.annihilatorMap ℤ 2 coefficientStep).hom
      actualKernelClass = 0 := by
    apply Subtype.ext
    exact two_twoX
  rw [computation_factoryXi, hk] at h
  exact h.trans computation.hom.hom.map_zero.symm

example : factoryXi ≠ 0 ∧ detector.hom factoryXi = op (2 : ZMod 4) :=
  ⟨factoryXi_ne_zero, detector_factoryXi⟩

example : ((ModuleCat.DerivedTensor.moduleFactoryHomology S Y 1).map coefficientStep).hom
    factoryXi = 0 := coefficientStep_kills_factoryXi

example : (ModuleCat.DerivedTensor.moduleDerivedTensorFactory S).obj Y ≅
    ModuleCat.DerivedTensor.coefficientComplexFamily (ComplexShape.down ℕ) Q.complex ⋙
      ComplexShape.embeddingDownNat.extendFunctor C ⋙ DerivedCategory.Q :=
  ModuleCat.DerivedTensor.moduleTensorProjectiveComputationIso S Q

example : (ModuleCat.DerivedTensor.moduleProjectiveCochain Y).IsStrictlyLE 0 := inferInstance

example : QuasiIso (ModuleCat.DerivedTensor.moduleProjectiveCochainAugmentation Y) :=
  inferInstance

example : (ModuleCat.DerivedTensor.moduleProjectiveCochain Y).IsKProjective := inferInstance

example : ModuleCat.DerivedTensor.moduleProjectiveCochainReplacements (R := S) ⋙
    DerivedCategory.Qh ≅ ModuleCat.DerivedTensor.KFlatReplacement.moduleComplex (R := S) ⋙
      DerivedCategory.Q :=
  ModuleCat.DerivedTensor.moduleProjectiveDerivedAugmentationIso

example : (ModuleCat.DerivedTensor.moduleDerivedTensorFactory S).obj Y ≅
    ModuleCat.DerivedTensor.KFlatReplacement.computedCoefficientFunctor Q.cochainComplex :=
  ModuleCat.DerivedTensor.boundedProjectiveTensorComputation Q.cochainComplex 0 Q.π'

example : ((ModuleCat.DerivedTensor.moduleDerivedTensorFactory S).obj Y).map coefficientStep ≫
      (ModuleCat.DerivedTensor.boundedProjectiveTensorComputation
        Q.cochainComplex 0 Q.π').hom.app X =
    (ModuleCat.DerivedTensor.boundedProjectiveTensorComputation Q.cochainComplex 0 Q.π').hom.app X ≫
      DerivedCategory.Q.map (Q.cochainComplex ◁
        (ModuleCat.DerivedTensor.KFlatReplacement.moduleComplex (R := S)).map coefficientStep) :=
  ModuleCat.DerivedTensor.boundedProjectiveTensorComputation_coefficient_naturality
    Q.cochainComplex 0 Q.π' coefficientStep

example : ModuleCat.DerivedTensor.moduleFactoryHomologyBifunctor (R := S) 1 ≅
    (curriedTensor C).leftDerivedBifunctor 1 :=
  ModuleCat.DerivedTensor.moduleFactoryTorComparison 1

example : IsZero ((ModuleCat.DerivedTensor.moduleFactoryHomology S U 1).obj X) :=
  ModuleCat.DerivedTensor.moduleFactoryHomology_projective_isZero U X 0

variable (T : ModuleCat.DerivedTensor.KFlatReplacement S)

private def modelHomologyComparison : (T.tensorHomology (-1)).obj Y ≅
    ModuleCat.DerivedTensor.moduleFactoryHomology S Y 1 :=
  Functor.isoWhiskerRight (T.moduleFactoryComparison.app Y)
    (DerivedCategory.homologyFunctor C (-1))

private def modelXi : ((T.tensorHomology (-1)).obj Y).obj X :=
  ((modelHomologyComparison T).app X).inv.hom factoryXi

private theorem modelComparison_modelXi :
    ((modelHomologyComparison T).app X).hom.hom (modelXi T) = factoryXi :=
  ModuleCat.hom_inv_apply ((modelHomologyComparison T).app X) factoryXi

private theorem modelXi_ne_zero : modelXi T ≠ 0 := by
  intro h
  have hc := congrArg ((modelHomologyComparison T).app X).hom.hom h
  rw [map_zero] at hc
  exact factoryXi_ne_zero ((modelComparison_modelXi T).symm.trans hc)

private theorem coefficientStep_kills_modelXi :
    (((T.tensorHomology (-1)).obj Y).map coefficientStep).hom (modelXi T) = 0 := by
  have hi : Function.Injective ((modelHomologyComparison T).app X).hom.hom :=
    (ModuleCat.mono_iff_injective ((modelHomologyComparison T).app X).hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom
    ((modelHomologyComparison T).hom.naturality coefficientStep) (modelXi T)
  change ((modelHomologyComparison T).app X).hom.hom
      ((((T.tensorHomology (-1)).obj Y).map coefficientStep).hom (modelXi T)) =
    ((ModuleCat.DerivedTensor.moduleFactoryHomology S Y 1).map coefficientStep).hom
      (((modelHomologyComparison T).app X).hom.hom (modelXi T)) at h
  rw [modelComparison_modelXi, coefficientStep_kills_factoryXi] at h
  exact h.trans ((modelHomologyComparison T).app X).hom.hom.map_zero.symm

example : modelXi T ≠ 0 ∧
    ((modelHomologyComparison T).app X).hom.hom (modelXi T) = factoryXi :=
  ⟨modelXi_ne_zero T, modelComparison_modelXi T⟩

example : (((T.tensorHomology (-1)).obj Y).map coefficientStep).hom (modelXi T) = 0 :=
  coefficientStep_kills_modelXi T

example : T.derivedTensorModules ≅ ModuleCat.DerivedTensor.moduleDerivedTensorFactory S :=
  T.moduleFactoryComparison

end Factory

end MathlibExtTest.DerivedTensor.ModuleFactoryIntegral
