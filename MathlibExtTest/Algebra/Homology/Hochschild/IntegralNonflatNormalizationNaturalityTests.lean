/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationHomology
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Integral normalization with nonflat polynomial coefficients

The coefficient module A = (ZMod 2)[X] is not flat over ℤ: multiplication by 2
annihilates its nonzero unit. In the actual Hochschild complex over ℤ, the chain
1 ⊗ X has a nonzero raw and normalized degree-one homology class, detected by the
polynomial derivative. The degree-two boundary on 1 ⊗ X ⊗ X is nonzero, detected
by constant coefficient in the coefficient slot and quadratic coefficient in the tail.

The nonidentity algebra translation X ↦ X + 1 fixes the normalized representative
1 ⊗ [X]. A coefficient map multiplying by X and lifting to a different carrier
universe retains its nonzero coefficient value through the native change map.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.Symmetric.IntegralNonflat

private abbrev R := ZMod 2
private abbrev A := Polynomial R

private def polynomialDerivation : Derivation ℤ A A where
  toLinearMap := (Polynomial.derivative : A →ₗ[R] A).restrictScalars ℤ
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul, mul_comm (Polynomial.derivative p) q, add_comm]

private def rawX : A ⊗[ℤ] TensorPower ℤ 1 A :=
  (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X)

private def normalizedX :
    A ⊗[ℤ] TensorPower ℤ 1 (ModuleCat.Algebra.Hochschild.quotientCarrier ℤ A) :=
  (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
    (fun _ : Fin 1 => (ModuleCat.Algebra.Hochschild.unitSubmodule ℤ A).mkQ Polynomial.X)

private def rawXX : A ⊗[ℤ] TensorPower ℤ 2 A :=
  (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 2 => Polynomial.X)

private theorem two_smul_one : (2 : ℤ) • (1 : A) = 0 := by
  have h2 : (2 : A) = 0 := by
    change Polynomial.C (2 : R) = 0
    norm_num
  norm_num [zsmul_eq_mul, h2]

example : (2 : ℤ) • (1 : A) = 0 := two_smul_one

example : ¬ Module.Flat ℤ A := by
  intro hflat
  letI : Module.Flat ℤ A := hflat
  have hregular : IsRegular (2 : ℤ) := by
    constructor <;> intro x y h <;> omega
  have hinj : Function.Injective (fun x : A => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  have h10 : (1 : A) = 0 := hinj (by rw [two_smul_one, smul_zero])
  exact one_ne_zero h10

private theorem rawX_derivation_value :
    degreeOneDerivation ℤ A A polynomialDerivation rawX = 1 := by
  rw [rawX, degreeOneDerivation_tprod]
  change Polynomial.derivative (Polynomial.X : A) • (1 : A) = 1
  simp only [Polynomial.derivative_X, one_smul]

private theorem normalizedX_derivation_value :
    normalizedDegreeOneDerivation ℤ A A polynomialDerivation normalizedX = 1 := by
  rw [normalizedX, normalizedDegreeOneDerivation_tprod]
  change Polynomial.derivative (Polynomial.X : A) • (1 : A) = 1
  simp only [Polynomial.derivative_X, one_smul]

example : algebraNormalizationLevelMap ℤ A A 1 rawX = normalizedX := by
  change (ModuleCat.Algebra.Hochschild.normalizationLevelMap ℤ A A 1).hom rawX = normalizedX
  rw [rawX, ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod]
  rfl

example : rawX ∉ LinearMap.range (algebraBoundary ℤ A A 1) :=
  degreeOneDerivation_not_boundary ℤ A A polynomialDerivation rawX
    (by rw [rawX_derivation_value]; exact one_ne_zero)

example : normalizedX ∉ LinearMap.range (algebraNormalizedBoundary ℤ A A 1) :=
  normalizedDegreeOneDerivation_not_boundary ℤ A A polynomialDerivation normalizedX
    (by rw [normalizedX_derivation_value]; exact one_ne_zero)

example : algebraRawDegreeOneClass ℤ A A rawX ≠ 0 :=
  algebraRawDegreeOneClass_ne_zero_of_derivation ℤ A A polynomialDerivation rawX
    (by rw [rawX_derivation_value]; exact one_ne_zero)

example : algebraNormalizedDegreeOneClass ℤ A A normalizedX ≠ 0 :=
  algebraNormalizedDegreeOneClass_ne_zero_of_derivation ℤ A A polynomialDerivation normalizedX
    (by rw [normalizedX_derivation_value]; exact one_ne_zero)

private def rawBoundaryDetector : A ⊗[ℤ] TensorPower ℤ 1 A →ₗ[ℤ] R :=
  (LinearMap.mul' ℤ R).comp
    ((TensorProduct.map ((Polynomial.lcoeff R 0).restrictScalars ℤ)
      ((Polynomial.lcoeff R 2).restrictScalars ℤ)).comp
        (ModuleCat.Algebra.Hochschild.oneEquiv ℤ A A).toLinearMap)

private theorem rawBoundaryDetector_tprod (m : A) (a : Fin 1 → A) :
    rawBoundaryDetector (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) =
      m.coeff 0 * (a 0).coeff 2 := by
  rw [rawBoundaryDetector, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.Algebra.Hochschild.oneEquiv_tprod, TensorProduct.map_tmul]
  rfl

private theorem rawXX_boundary_value :
    rawBoundaryDetector (algebraBoundary ℤ A A 1 rawXX) = 1 := by
  letI : Module Aᵐᵒᵖ A := Module.oppositeOfCommutingAction A A
  letI : SMulCommClass A Aᵐᵒᵖ A := Module.oppositeOfCommutingAction_actionsComm A A
  letI : SMulCommClass ℤ Aᵐᵒᵖ A :=
    Module.oppositeOfCommutingAction_smulComm A A (R := ℤ)
  letI : IsScalarTower ℤ Aᵐᵒᵖ A :=
    Module.oppositeOfCommutingAction_isScalarTower A A (R := ℤ)
  change rawBoundaryDetector
    (((ModuleCat.Algebra.Hochschild.chainComplex ℤ A A).d 2 1).hom rawXX) = 1
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d]
  simp only [rawXX, ModuleCat.Algebra.Hochschild.boundary_two_tprod,
    map_add, map_sub, rawBoundaryDetector_tprod]
  change (Polynomial.X : A).coeff 0 * (Polynomial.X : A).coeff 2 -
      (1 : A).coeff 0 * (Polynomial.X * Polynomial.X : A).coeff 2 +
        (Polynomial.X : A).coeff 0 * (Polynomial.X : A).coeff 2 = 1
  norm_num [Polynomial.coeff_mul]

example : algebraBoundary ℤ A A 1 rawXX ≠ 0 := by
  intro h
  have hv := rawXX_boundary_value
  rw [h, map_zero] at hv
  exact zero_ne_one hv

example : degreeOneDerivation ℤ A A polynomialDerivation
    (algebraBoundary ℤ A A 1 rawXX) = 0 :=
  degreeOneDerivation_boundary_apply ℤ A A polynomialDerivation rawXX

private def translation : A →ₐ[ℤ] A :=
  (Polynomial.aeval (Polynomial.X + 1 : A) : A →ₐ[R] A).restrictScalars ℤ

private theorem translation_X : translation Polynomial.X = Polynomial.X + 1 := by
  change (Polynomial.aeval (Polynomial.X + 1 : A) : A →ₐ[R] A) Polynomial.X = Polynomial.X + 1
  simp only [Polynomial.aeval_X]

example : translation ≠ AlgHom.id ℤ A := by
  intro h
  have hx := DFunLike.congr_fun h Polynomial.X
  rw [translation_X, AlgHom.id_apply] at hx
  have h10 : (1 : A) = 0 := add_left_cancel (hx.trans (add_zero Polynomial.X).symm)
  exact one_ne_zero h10

private def translationCoefficient : A →ₛₗ[translation.toRingHom] A where
  toFun := translation
  map_add' := translation.map_add
  map_smul' a m := by
    simpa only [smul_eq_mul] using translation.map_mul a m

example : algebraNormalizedChangeLevel translation translationCoefficient 1 normalizedX =
    normalizedX := by
  rw [normalizedX, algebraNormalizedChangeLevel_tprod]
  have hq1 : (ModuleCat.Algebra.Hochschild.unitSubmodule ℤ A).mkQ (1 : A) = 0 := by
    change (1 : A) ∈ LinearMap.ker (ModuleCat.Algebra.Hochschild.unitSubmodule ℤ A).mkQ
    rw [Submodule.ker_mkQ]
    exact ModuleCat.Algebra.Hochschild.one_mem_unitSubmodule ℤ A
  simp only [translationCoefficient, AlgHom.map_one, translation_X, map_add, hq1, add_zero]

private def coefficientX : A →ₗ[A] ULift.{1} A where
  toFun m := ULift.up (Polynomial.X * m)
  map_add' m n := congrArg ULift.up (mul_add Polynomial.X m n)
  map_smul' a m := by
    apply ULift.ext
    change Polynomial.X * (a * m) = a * (Polynomial.X * m)
    ring

example :
    ((coefficientChainMapAt.{0, 0, 0, 0, 1, 0} (AlgHom.id ℤ A)
      (coefficientX.restrictScalars ℤ) (fun a m => coefficientX.map_smul a m)).f 1).hom
        (ULift.up (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X)) =
      ULift.up (ULift.up (Polynomial.X : A)) ⊗ₜ[ℤ]
        PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X) := by
  rw [coefficientChainMapAt_f_tprod]
  simp only [LinearMap.restrictScalars_apply, coefficientX, mul_one, AlgHom.id_apply]

end ModuleCat.Algebra.Hochschild.Symmetric.IntegralNonflat
