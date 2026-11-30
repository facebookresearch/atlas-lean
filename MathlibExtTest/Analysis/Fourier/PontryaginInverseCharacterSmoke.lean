/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.Pontryagin.IntegralData
import Mathlib.Tactic.NormNum

/-!
# The inverse-character sign at a point of the circle

The identity character and a unit point mass at `I` distinguish conjugation from
forward evaluation. The same constant coefficient has an integrable Haar kernel.
-/

noncomputable section
open MeasureTheory
open scoped CompactlySupported

namespace PontryaginInverseCharacterSmoke

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

private def imaginaryPoint : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private def identityCharacter : PontryaginDual Circle := ContinuousMonoidHom.id Circle

private theorem identityCharacter_apply (z : Circle) : identityCharacter z = z := rfl
private theorem imaginaryPoint_coe : (imaginaryPoint : ℂ) = Complex.I := rfl

private def unitCoefficient : C_c(Circle, ℂ) where
  toFun _ := 1
  continuous_toFun := continuous_const
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

private theorem unitCoefficient_apply (z : Circle) : unitCoefficient z = 1 := rfl

private theorem inverse_value :
    PontryaginDual.fourierIntegral (Measure.dirac imaginaryPoint) unitCoefficient
      identityCharacter = -Complex.I := by
  rw [PontryaginDual.fourierIntegral_apply, integral_dirac]
  rw [identityCharacter_apply, unitCoefficient_apply, imaginaryPoint_coe]
  change (starRingEnd ℂ) Complex.I * (1 : ℂ) = -Complex.I
  rw [Complex.conj_I, mul_one]

example :
    PontryaginDual.fourierIntegral (Measure.dirac imaginaryPoint) unitCoefficient
      identityCharacter = -Complex.I ∧
    PontryaginDual.fourierIntegral (Measure.dirac imaginaryPoint) unitCoefficient
      identityCharacter ≠ Complex.I := by
  refine ⟨inverse_value, ?_⟩
  rw [inverse_value]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

-- This is the public compact-support theorem on the actual Haar measure of Circle.
example : Integrable (fun z : Circle => star (z : ℂ)) (Measure.haar : Measure Circle) := by
  have hkernel := PontryaginDual.integrable_haarFourierKernel
    (Measure.haar : Measure Circle) unitCoefficient identityCharacter
  simpa only [identityCharacter_apply, unitCoefficient_apply, mul_one] using hkernel

end PontryaginInverseCharacterSmoke
