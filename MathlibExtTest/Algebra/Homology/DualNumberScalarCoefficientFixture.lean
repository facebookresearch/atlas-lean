/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveScalarExtension
import Mathlib.Algebra.DualNumber
import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectivePi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

/-!
# Dual numbers and their augmentation module

Put S = ℤ[ε]/(ε²) and give ℤ its S-action through augmentation.
As ℤ-modules, S is free of rank two with basis 1, ε, and the
augmentation module is free of rank one.

Tensoring the inclusion x ↦ xε with the augmentation module kills
the nonzero tensor 1 ⊗ 1. Thus the augmentation module is not flat over S.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct DualNumber

namespace MathlibExtTest.DualNumberScalarCoefficientFixture

abbrev S := DualNumber ℤ

def scalar : ℤ →+* S := TrivSqZeroExt.inlHom ℤ ℤ
def augmentation : S →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

abbrev scalarModule := ModuleCat.FiniteProjectiveScalarExtension.scalarModule scalar
abbrev coefficient : ModuleCat S :=
  (ModuleCat.restrictScalars augmentation).obj (ModuleCat.of ℤ ℤ)
abbrev restrictedCoefficient :=
  ModuleCat.FiniteProjectiveRestrictedTensorLimits.restricted scalar coefficient

/-- Coordinates in the ℤ-basis 1, ε of the dual-number algebra. -/
def scalarCoordinates : scalarModule ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun s := ![TrivSqZeroExt.fst s, TrivSqZeroExt.snd s]
  invFun x := TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (x 1)
  left_inv s := by ext <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' s t := by ext i; fin_cases i <;> simp
  map_smul' r s := by
    ext i
    fin_cases i <;>
      simp [ModuleCat.restrictScalars.smul_def, scalar, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.snd_mul, smul_eq_mul]

/-- The finite dual basis associated to the basis 1, ε. -/
def scalarDualBasis : Module.FiniteDualBasis (R := ℤ) (M := scalarModule) where
  width := 2
  vector j := scalarCoordinates.symm (Pi.single j 1)
  coordinate := scalarCoordinates.toLinearMap
  reconstruct s := by
    apply scalarCoordinates.injective
    simp [Fin.sum_univ_two, Pi.single_apply]

instance scalar_finite : Module.Finite ℤ scalarModule :=
  Module.Finite.of_surjective scalarCoordinates.symm.toLinearMap scalarCoordinates.symm.surjective

instance scalar_projective : Module.Projective ℤ scalarModule :=
  Module.Projective.of_equiv scalarCoordinates.symm

/-- The augmentation module restricts along ℤ → S to the usual integer module. -/
def coefficientCoordinates : restrictedCoefficient ≃ₗ[ℤ] ℤ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    simp [ModuleCat.restrictScalars.smul_def, scalar, augmentation, smul_eq_mul]

instance coefficient_finite : Module.Finite ℤ restrictedCoefficient :=
  Module.Finite.of_surjective coefficientCoordinates.symm.toLinearMap
    coefficientCoordinates.symm.surjective

instance coefficient_projective : Module.Projective ℤ restrictedCoefficient :=
  Module.Projective.of_equiv coefficientCoordinates.symm

/-- The S-linear augmentation map S → ℤ. -/
def quotient : ModuleCat.of S S ⟶ coefficient := ModuleCat.ofHom
  { toFun s := augmentation s
    map_add' s t := augmentation.map_add s t
    map_smul' s t := by
      change augmentation (s * t) = augmentation s * augmentation t
      exact augmentation.map_mul s t }

/-- The S-linear inclusion x ↦ xε of the augmentation module into the ε-ideal. -/
def epsilonInclusion : coefficient →ₗ[S] S where
  toFun x := TrivSqZeroExt.inr x
  map_add' x y := by simp
  map_smul' s x := by
    ext <;> simp [ModuleCat.restrictScalars.smul_def, augmentation,
      TrivSqZeroExt.snd_mul, smul_eq_mul]

theorem epsilonInclusion_injective : Function.Injective epsilonInclusion := by
  intro x y h
  exact congrArg TrivSqZeroExt.snd h

private def multiply : coefficient →ₗ[S] coefficient →ₗ[S] coefficient where
  toFun x :=
    { toFun y := x * y
      map_add' y z := mul_add x y z
      map_smul' s y := by
        change x * (augmentation s * y) = augmentation s * (x * y)
        ring }
  map_add' x y := by ext z; exact add_mul x y z
  map_smul' s x := by
    ext y
    change (augmentation s * x) * y = augmentation s * (x * y)
    ring

private theorem one_tensor_one_nonzero :
    (1 : coefficient) ⊗ₜ[S] (1 : coefficient) ≠ 0 := by
  intro h
  have hh := congrArg (TensorProduct.lift multiply) h
  norm_num [TensorProduct.lift_tmul, multiply] at hh

/-- Tensoring the ε-ideal inclusion with the augmentation module sends 1 ⊗ 1 to zero. -/
theorem tensor_epsilon_kills_one :
    epsilonInclusion.lTensor coefficient ((1 : coefficient) ⊗ₜ[S] (1 : coefficient)) = 0 := by
  change (1 : coefficient) ⊗ₜ[S] (TrivSqZeroExt.inr 1 : S) = 0
  have hz : (TrivSqZeroExt.inr (1 : ℤ) : S) • (1 : coefficient) = 0 := by
    simp [ModuleCat.restrictScalars.smul_def, augmentation]
  have h := TensorProduct.smul_tmul (TrivSqZeroExt.inr (1 : ℤ) : S)
    (1 : coefficient) (1 : S)
  simpa only [hz, smul_eq_mul, mul_one, TensorProduct.zero_tmul] using h.symm

/-- The augmentation module is not flat over the dual-number algebra. -/
theorem coefficient_nonflat : ¬ Module.Flat S coefficient := by
  intro h
  letI : Module.Flat S coefficient := h
  have hi : Function.Injective (epsilonInclusion.lTensor coefficient) :=
    Module.Flat.lTensor_preserves_injective_linearMap epsilonInclusion epsilonInclusion_injective
  exact one_tensor_one_nonzero (hi (by simpa only [map_zero] using tensor_epsilon_kills_one))

example : Module.Finite ℤ scalarModule := inferInstance
example : Module.Projective ℤ scalarModule := inferInstance
example : Module.Finite ℤ restrictedCoefficient := inferInstance
example : Module.Projective ℤ restrictedCoefficient := inferInstance
example : ¬ Module.Flat S coefficient := coefficient_nonflat
example : quotient (TrivSqZeroExt.inl (3 : ℤ)) = 3 := rfl
example : quotient (ε : S) = 0 := rfl

end MathlibExtTest.DualNumberScalarCoefficientFixture
