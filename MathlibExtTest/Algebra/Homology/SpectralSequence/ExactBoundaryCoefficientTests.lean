/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ExactBoundaryCoefficient
public import MathlibExtTest.Algebra.Homology.SpectralSequence.ExactBoundaryForgetTests

/-!
# Native scalar coefficient transformations on finite snake defects

Integer scalar multiplication is a native natural endomorphism of the
module-to-additive-group forgetful functor. On the original finite quotient,
its component is the same map as the full scalar spectral-sequence morphism.
The preserved-kernel chart identifies its action on the original class of
four. Scalar two annihilates that class and scalar three fixes it.

The coefficient transformation derives the mapped snake square. Its
connecting value on the preserved nonzero kernel class follows from that
square and the original finite boundary calculation.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.ExactBoundaryCoefficient

open CategoryTheory Limits CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger
open MathlibExtTest.PositiveStageCoefficient
open MathlibExtTest.BoundarySnakeScalar
open MathlibExtTest.ExactBoundaryForget

local notation "F" => forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "s1" => initialPageStage S (0, 0) 1
local notation "Q" => cokernel (kernel.ι s1.proj)
local notation "q" d => positiveStageKernelQuotientMap (scalarHom d) (0, 0) 0
local notation "φ" => positiveBoundaryQuotientSequenceMap (scalarHom 2) (0, 0) 0
local notation "κ2" => PreservesKernel.iso F (q 2)
local notation "δF2" => positiveBoundaryMappedConnecting F (scalarHom 2) (0, 0) 0

/-- This is the native scalar natural transformation of the exact forgetful functor. -/
def coefficient (d : ℤ) : F ⟶ F := (ModuleCat.smulNatTrans ℤ d).asHom

theorem coefficient_app_apply (d : ℤ) (M : ModuleCat.{0} ℤ) (x : M) :
    (coefficient d).app M x = d • x := rfl

/-- The original full scalar quotient map acts by the same integer scalar. -/
theorem quotient_scalar_apply (d : ℤ) (x : Q) : q d x = d • x := by
  let χ := initialPageStageKernelQuotientIso S (0, 0) 1
  apply (ModuleCat.mono_iff_injective χ.hom).mp inferInstance
  rw [χ.hom.hom.map_smul]
  have h := congrArg (fun f => f x)
    (positiveStageKernelQuotientMap_chart (scalarHom d) (0, 0) 0)
  simp only [ModuleCat.comp_apply] at h
  rw [scalarHom_apply] at h
  exact h

theorem coefficient_quotient_map (d : ℤ) : (coefficient d).app Q = F.map (q d) := by
  ext x
  change (coefficient d).app Q x = q d x
  exact (coefficient_app_apply d Q x).trans (quotient_scalar_apply d x).symm

def coefficientKernelMap (d : ℤ) : kernel (F.map (q 2)) ⟶ kernel (F.map (q 2)) :=
  ShortComplex.canonicalSnakeCoefficientKernelMap (coefficient d) φ

def coefficientCokernelMap (d : ℤ) : cokernel (F.map φ.τ₁) ⟶ cokernel (F.map φ.τ₁) :=
  ShortComplex.canonicalSnakeCoefficientCokernelMap (coefficient d) φ

/-- The coefficient kernel chart carries the actual native scalar action on the original class. -/
theorem coefficientKernel_value (d : ℤ) :
    coefficientKernelMap d forgottenKernelFour = κ2.hom (d • kernelValue) := by
  have h := congrArg (fun f => f kernelValue)
    (ShortComplex.canonicalSnakeCoefficientKernelChart (coefficient d) φ)
  simpa only [AddCommGrpCat.comp_apply, coefficientKernelMap, coefficient_app_apply,
    forgottenKernelFour] using h

theorem kernelValue_two_zero : (2 : ℤ) • kernelValue = 0 := by
  apply (ModuleCat.mono_iff_injective (kernel.ι (q 2))).mp inferInstance
  rw [(kernel.ι (q 2)).hom.map_smul, (kernel.ι (q 2)).hom.map_zero,
    kernelValue_inclusion, ← quotient_scalar_apply 2 (finiteClass 4), scalar_two_class_four_zero]

theorem kernelValue_three_eq : (3 : ℤ) • kernelValue = kernelValue := by
  calc
    (3 : ℤ) • kernelValue = ((1 : ℤ) + 2) • kernelValue := by norm_num
    _ = kernelValue := by rw [add_smul, one_smul, kernelValue_two_zero, add_zero]

theorem coefficientKernel_two_zero : coefficientKernelMap 2 forgottenKernelFour = 0 := by
  rw [coefficientKernel_value, kernelValue_two_zero]
  exact κ2.hom.hom.map_zero

theorem coefficientKernel_three_eq :
    coefficientKernelMap 3 forgottenKernelFour = forgottenKernelFour := by
  simpa only [kernelValue_three_eq, forgottenKernelFour] using coefficientKernel_value 3

theorem coefficientKernel_two_not_mono : ¬ Mono (coefficientKernelMap 2) := by
  intro h
  apply forgottenKernelFour_ne_zero
  apply (AddCommGrpCat.mono_iff_injective (coefficientKernelMap 2)).mp h
  rw [coefficientKernel_two_zero, (coefficientKernelMap 2).hom.map_zero]

theorem coefficientKernel_three_ne_zero : coefficientKernelMap 3 forgottenKernelFour ≠ 0 := by
  simpa only [coefficientKernel_three_eq] using forgottenKernelFour_ne_zero

/-- The scalar natural transformation itself derives the coefficient connecting square. -/
theorem coefficient_connecting_square (d : ℤ) :
    δF2 ≫ coefficientCokernelMap d = coefficientKernelMap d ≫ δF2 :=
  ShortComplex.canonicalSnakeConnecting_coefficient_naturality (coefficient d) φ
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)
    (positiveBoundaryQuotientSequence_shortExact S (0, 0) 0)

theorem coefficient_connecting_value (d : ℤ) :
    δF2 (coefficientKernelMap d forgottenKernelFour) =
      coefficientCokernelMap d (δF2 forgottenKernelFour) := by
  simpa only [AddCommGrpCat.comp_apply] using
    (congrArg (fun f => f forgottenKernelFour) (coefficient_connecting_square d)).symm

theorem coefficient_connecting_value_zero (d : ℤ) :
    δF2 (coefficientKernelMap d forgottenKernelFour) = 0 := by
  rw [coefficient_connecting_value, forgotten_connecting_value_zero]
  exact (coefficientCokernelMap d).hom.map_zero

example : (coefficient 2).app Q = F.map (q 2) := coefficient_quotient_map 2
example : coefficientKernelMap 2 forgottenKernelFour = 0 := coefficientKernel_two_zero
example : ¬ Mono (coefficientKernelMap 2) := coefficientKernel_two_not_mono
example : coefficientKernelMap 3 forgottenKernelFour = forgottenKernelFour :=
  coefficientKernel_three_eq
example : coefficientKernelMap 3 forgottenKernelFour ≠ 0 := coefficientKernel_three_ne_zero
example : δF2 (coefficientKernelMap 3 forgottenKernelFour) = 0 :=
  coefficient_connecting_value_zero 3

end MathlibExtTest.ExactBoundaryCoefficient
