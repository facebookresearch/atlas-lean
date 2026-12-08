/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.RestrictedTensorCancellationCompletion
import MathlibExtTest.Algebra.Homology.DualNumberAugmentationCompletionClients

/-!
# Actual nonflat outer tensor cancellation in negative-cyclic completion

The augmentation coefficient of ℤ[ε]/ε² is nonflat over that scalar
algebra. Native cancellation nevertheless identifies the whole ℤ-input
composite with its finite-projective restricted tensor coefficient.
The actual nested unit tensor returns T at a late mapped-column holim
coordinate. The ε tensor is killed by the augmentation action, and the
same canonical cancellation preserves the native Milnor sequence maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct DualNumber
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.DualNumberCancellationCompletionClients

abbrev S := DualNumberScalarCoefficientFixture.S
abbrev f := DualNumberScalarCoefficientFixture.scalar
abbrev coefficient := DualNumberScalarCoefficientFixture.coefficient
abbrev SR := DualNumberScalarCoefficientFixture.scalarModule
abbrev M := DualNumberScalarCompletionClients.M
abbrev P := NegativeCyclicCompletionFixture.polynomial

local instance : Algebra ℤ S := f.toAlgebra

abbrev E := (ModuleCat.extendScalars f : ModuleCat ℤ ⥤ ModuleCat S)
abbrev B := ((ModuleCat.tensorBifunctorAt S).obj coefficient : ModuleCat S ⥤ ModuleCat S)
abbrev Ω := E ⋙ B
abbrev Ψ := (ModuleCat.TensorRestriction.functorForMap f coefficient : ModuleCat ℤ ⥤ ModuleCat S)
abbrev c := ModuleCat.TensorRestriction.cancellationNatIso ℤ S coefficient
abbrev F := Ω.mapHomologicalComplex (.up ℤ)
abbrev G := Ψ.mapHomologicalComplex (.up ℤ)

def unitInput : Ω.obj (M.complex.X 0) :=
  (1 : coefficient) ⊗ₜ[S] ((1 : SR) ⊗ₜ[ℤ]
    NegativeCyclicCompletionFixture.everywhere NegativeCyclicCompletionFixture.torsion Polynomial.X)

def epsilonInput : Ω.obj (M.complex.X 0) :=
  (1 : coefficient) ⊗ₜ[S] ((ε : SR) ⊗ₜ[ℤ]
    NegativeCyclicCompletionFixture.everywhere NegativeCyclicCompletionFixture.torsion Polynomial.X)

/-- The original restricted coefficient reader is fixed before any
cancellation or holim comparison. -/
def rawRead (i : ℕ) (n : ℤ) (x : Ψ.obj (M.complex.X n)) : P :=
  ((TensorProduct.lid ℤ (M.complex.X n))
    (TensorProduct.map DualNumberScalarCoefficientFixture.coefficientCoordinates.toLinearMap
      LinearMap.id x) i).1

theorem cancellation_unit :
    c.hom.app (M.complex.X 0) unitInput =
      (1 : coefficient) ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.everywhere
        NegativeCyclicCompletionFixture.torsion Polynomial.X := by
  rw [unitInput, ModuleCat.RestrictedTensorCancellationCompletion.cancellation_tmul]
  simp only [one_smul]

theorem cancellation_epsilon : c.hom.app (M.complex.X 0) epsilonInput = 0 := by
  rw [epsilonInput, ModuleCat.RestrictedTensorCancellationCompletion.cancellation_tmul]
  simp [ModuleCat.restrictScalars.smul_def, DualNumberScalarCoefficientFixture.augmentation,
    DualNumber.eps]

theorem cancellation_late_read : rawRead 137 0 (c.hom.app (M.complex.X 0) unitInput) = Polynomial.X := by
  rw [cancellation_unit]
  simp [rawRead, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    DualNumberScalarCoefficientFixture.coefficientCoordinates,
    NegativeCyclicCompletionFixture.everywhere]

/-- The same restricted coefficient is read from the native first holim
coordinate and the actual width-(i+1) mapped column. -/
def holimRead (i : ℕ) (n : ℤ) (x : (FunctorImageCompletion.holim Ψ M).X n) : P :=
  ((TensorProduct.lid ℤ ((FiniteColumns.complex M (i + 1)).X n))
    (TensorProduct.map DualNumberScalarCoefficientFixture.coefficientCoordinates.toLinearMap
      LinearMap.id
      ((Pi.π (fun k : ℕ => (FunctorImageCompletion.tower Ψ M).obj (op k)) (i + 1)).f n
        (CochainComplex.sequentialHomotopyLimitFirst (FunctorImageCompletion.tower Ψ M) n x)))
      ⟨i, Nat.lt_succ_self i⟩).1

theorem target_completion_read (x : M.complex.X 0) :
    holimRead 137 0 ((FunctorImageCompletion.comparison Ψ M).f 0
      ((1 : coefficient) ⊗ₜ[ℤ] x)) = (x 137).1 := by
  have h := ConcreteCategory.congr_hom
    (FunctorImageCompletion.comparison_first_projection Ψ M 0 138)
      ((1 : coefficient) ⊗ₜ[ℤ] x)
  have hr := congrArg (fun y =>
    ((TensorProduct.lid ℤ ((FiniteColumns.complex M 138).X 0))
      (TensorProduct.map DualNumberScalarCoefficientFixture.coefficientCoordinates.toLinearMap
        LinearMap.id y) ⟨137, by decide⟩).1) h
  simpa [holimRead, ModuleCat.TensorRestriction.functorForMap_map_tmul,
    TensorProduct.map_tmul, TensorProduct.lid_tmul,
    DualNumberScalarCoefficientFixture.coefficientCoordinates, FiniteColumns.projection_f,
    FiniteColumns.restrict, NegativeCyclicCompletionFixture.model] using hr

/-- The whole composite and its native cancellation return the same
actual polynomial at the arbitrarily late mapped-column holim coordinate. -/
theorem composite_completion_read :
    holimRead 137 0
      ((FunctorImageCoefficientNaturality.map Ω Ψ c.hom M).f 0
        ((FunctorImageCompletion.comparison Ω M).f 0 unitInput)) = Polynomial.X := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f 0)
      (FunctorImageCoefficientNaturality.comparison_square Ω Ψ c.hom M)) unitInput
  have hr := congrArg (holimRead 137 0) h
  rw [cancellation_unit] at hr
  simpa only [target_completion_read, NegativeCyclicCompletionFixture.everywhere] using hr.symm

example : ¬ Module.Flat S coefficient := DualNumberScalarCoefficientFixture.coefficient_nonflat
example : PreservesFiniteLimits Ω := inferInstance
example : PreservesLimitsOfShape (Discrete ℕ) Ω := inferInstance
example : PreservesLimitsOfShape ℕᵒᵖ Ω := inferInstance
example : c.hom.app (M.complex.X 0) epsilonInput = 0 := cancellation_epsilon
example : rawRead 137 0 (c.hom.app (M.complex.X 0) unitInput) = Polynomial.X := cancellation_late_read

example : holimRead 137 0
    ((FunctorImageCoefficientNaturality.map Ω Ψ c.hom M).f 0
      ((FunctorImageCompletion.comparison Ω M).f 0 unitInput)) = Polynomial.X :=
  composite_completion_read

end MathlibExtTest.DualNumberCancellationCompletionClients
