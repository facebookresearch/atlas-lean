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
# Tensor cancellation with nonflat dual-number coefficients

For S = ℤ[ε]/(ε²), the augmentation module ℤ is nonflat over S.
Tensor cancellation identifies ℤ ⊗_S (S ⊗_ℤ X) with ℤ ⊗_ℤ X,
an exact functor of X that preserves products and sequential limits.

For the constant polynomial input T, cancellation sends 1 ⊗ (1 ⊗ x)
to 1 ⊗ x and sends 1 ⊗ (ε ⊗ x) to zero. The polynomial T is detected
at a late finite-column coordinate of the mapped-column homotopy limit.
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

/-- The polynomial coordinate projection on the restricted coefficient tensor. -/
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

/-- The polynomial coordinate projection through the first homotopy-limit component
and the finite column of width i + 1. -/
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

/-- The completion comparison and tensor cancellation preserve the polynomial T
at the specified finite-column coordinate. -/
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
