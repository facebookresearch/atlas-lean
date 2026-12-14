/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveCoefficientFunctor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Original polynomial classes under a semilinear positive shuffle map

The ground ring is `ℤ`, the algebra is `(ZMod 6)[X]`, and the coefficient module is
`ULift (ZMod 6)` with algebra action by evaluation at zero. The algebra morphism sends
`X` to `C 2 * X`, while the coefficient map multiplies by two. Their compatibility is
proved from the original augmentation.

No both-positive shuffle relation occurs in degree one. An original tensor reader
therefore detects the class of `1 ⊗ X`, its nonzero image `4X`, and the nonzero class
of `3 ⊗ X` killed by the same actual map. No nonzero-class or invertibility premise is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct BigOperators
open ModuleCat.Algebra.Hochschild.Symmetric

namespace PositiveSemilinearPolynomialTests

abbrev R := ZMod 6
abbrev A := Polynomial R
abbrev M := ULift.{1} R

def augmentation : A →+* R := Polynomial.evalRingHom 0

local instance polynomialCoefficientModule : Module A M := Module.compHom M augmentation
local instance polynomialCoefficientTower : IsScalarTower ℤ A M := inferInstance
local instance polynomialCoefficientSmulComm : SMulCommClass ℤ A M := inferInstance

/-- The coefficient inclusion, viewed over the actual integer ground ring. -/
def coefficientAlgebraMap : R →ₐ[ℤ] A where
  toRingHom := Polynomial.C
  commutes' r := by
    change Polynomial.C (r : R) = (r : A)
    exact map_intCast Polynomial.C r

/-- The original algebra morphism, with a nonidentity variable image. -/
def algebraMap : A →ₐ[ℤ] A :=
  Polynomial.aevalTower coefficientAlgebraMap (Polynomial.C 2 * Polynomial.X)

@[simp]
theorem algebraMap_X : algebraMap Polynomial.X = Polynomial.C 2 * Polynomial.X := by
  simp only [algebraMap, Polynomial.aevalTower_X]

@[simp]
theorem algebraMap_C (r : R) : algebraMap (Polynomial.C r) = Polynomial.C r := by
  simp only [algebraMap, Polynomial.aevalTower_C]

/-- Evaluation at zero is unchanged by the actual algebra morphism. -/
theorem augmentation_algebraMap (p : A) : augmentation (algebraMap p) = augmentation p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r =>
      simp [augmentation, algebraMap, coefficientAlgebraMap, Polynomial.aevalTower,
        Polynomial.eval₂_monomial]

def coefficientTwo : M →ₗ[ℤ] M := 2 • LinearMap.id

@[simp]
theorem coefficientTwo_up (r : R) : coefficientTwo (ULift.up r) = ULift.up (2 * r) := by
  apply ULift.ext
  change (2 : ℤ) • r = (2 : R) * r
  simp only [two_smul, two_mul]

/-- The same coefficient map is compatible with both original algebra actions. -/
theorem coefficientTwo_compatible (a : A) (m : M) :
    coefficientTwo (a • m) = algebraMap a • coefficientTwo m := by
  change (2 : ℤ) • (augmentation a • m) =
    augmentation (algebraMap a) • ((2 : ℤ) • m)
  rw [augmentation_algebraMap]
  exact smul_comm (2 : ℤ) (augmentation a) m

def complex : ChainComplex (ModuleCat.{1} A) ℕ :=
  algebraPositiveQuotientComplex ℤ A M

/-- The actual algebra-linear map into the target restricted along `X ↦ 2X`. -/
def coefficientMap : complex ⟶
    ((ModuleCat.restrictScalars algebraMap.toRingHom).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj complex :=
  algebraPositiveQuotientMap algebraMap coefficientTwo (by exact coefficientTwo_compatible)

def word (r : R) (p : A) : M ⊗[ℤ] TensorPower ℤ 1 A :=
  (ULift.up r : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => p)

def originalClass (r : R) (p : A) : complex.X 1 :=
  (algebraPositiveRelations ℤ A M 1).mkQ (word r p)

def coefficientToPolynomial : M →ₗ[ℤ] A :=
  ((Polynomial.C : R →+* A).toAddMonoidHom.toIntLinearMap).comp
    (ULift.moduleEquiv : M ≃ₗ[ℤ] R).toLinearMap

/-- This is an original tensor reader, independent of any quotient comparison premise. -/
def readRaw : M ⊗[ℤ] TensorPower ℤ 1 A →ₗ[ℤ] A :=
  (LinearMap.mul' ℤ A).comp
    (TensorProduct.map coefficientToPolynomial
      (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℤ (Fin 1) A)))

theorem readRaw_word (r : R) (p : A) : readRaw (word r p) = Polynomial.C r * p := by
  unfold readRaw word
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, PiTensorProduct.lift.tprod]
  change LinearMap.mul' ℤ A (Polynomial.C r ⊗ₜ[ℤ] (∏ _ : Fin 1, p)) = Polynomial.C r * p
  rw [Fin.prod_univ_one, LinearMap.mul'_apply]

theorem relations_one_zero : algebraPositiveRelations ℤ A M 1 = ⊥ :=
  algebraPositiveRelations_low ℤ A M 1 (by decide)

theorem rawRelations_one_zero : rawPositiveRelations ℤ A M 1 = ⊥ := by
  rw [← algebraPositiveRelations_restrictScalars, relations_one_zero]

/-- Descent is earned from the absence of both-positive relations in degree one. -/
def readClass : complex.X 1 →ₗ[ℤ] A :=
  ((rawPositiveRelations ℤ A M 1).liftQ readRaw
    (by simpa only [rawRelations_one_zero] using
      (bot_le : (⊥ : Submodule ℤ (M ⊗[ℤ] TensorPower ℤ 1 A)) ≤ LinearMap.ker readRaw))).comp
    (algebraPositiveQuotientLevelEquiv ℤ A M 1).toLinearMap

theorem readClass_originalClass (r : R) (p : A) :
    readClass (originalClass r p) = Polynomial.C r * p := by
  simpa only [readClass, originalClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    algebraPositiveQuotientLevelEquiv_mk, Submodule.liftQ_apply] using readRaw_word r p

theorem originalClass_zero (p : A) : originalClass 0 p = 0 := by
  change (algebraPositiveRelations ℤ A M 1).mkQ
    ((0 : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => p)) = 0
  rw [TensorProduct.zero_tmul, map_zero]

/-- The constructed map retains both the coefficient and algebra inputs. -/
theorem coefficientMap_originalClass (r : R) (p : A) :
    (coefficientMap.f 1).hom (originalClass r p) =
      originalClass (2 * r) (algebraMap p) := by
  simp only [coefficientMap, originalClass, word, algebraPositiveQuotientMap_f_mk,
    ModuleCat.Algebra.Hochschild.linearMap_tprod, coefficientTwo_up]

theorem originalClass_one_X_nonzero : originalClass 1 Polynomial.X ≠ 0 := by
  intro h
  have hc := congrArg (fun p : A => p.coeff 1) (congrArg readClass h)
  norm_num [readClass_originalClass] at hc

theorem originalClass_three_X_nonzero : originalClass 3 Polynomial.X ≠ 0 := by
  intro h
  have hc := congrArg (fun p : A => p.coeff 1) (congrArg readClass h)
  norm_num [readClass_originalClass] at hc

/-- The literal target readout is `4X`, so the actual map is nonzero. -/
theorem coefficientMap_one_X_read :
    readClass ((coefficientMap.f 1).hom (originalClass 1 Polynomial.X)) =
      Polynomial.C (4 : R) * Polynomial.X := by
  calc
    _ = Polynomial.C (2 : R) * (Polynomial.C (2 : R) * Polynomial.X) := by
      simp only [coefficientMap_originalClass, algebraMap_X, readClass_originalClass, mul_one]
    _ = Polynomial.C ((2 : R) * 2) * Polynomial.X := by
      rw [map_mul, mul_assoc]
    _ = _ := congrArg (fun r : R => Polynomial.C r * Polynomial.X) (by decide)

theorem coefficientMap_one_X_nonzero :
    (coefficientMap.f 1).hom (originalClass 1 Polynomial.X) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : A => p.coeff 1) (congrArg readClass h)
  norm_num [coefficientMap_one_X_read] at hc

/-- A nonzero original class is killed by the same earned map. -/
theorem coefficientMap_three_X_zero :
    (coefficientMap.f 1).hom (originalClass 3 Polynomial.X) = 0 := by
  have h : (2 : R) * 3 = 0 := by decide
  rw [coefficientMap_originalClass, h, originalClass_zero]

theorem coefficientMap_component_not_injective :
    ¬ Function.Injective (coefficientMap.f 1).hom := by
  intro h
  have hz : originalClass 3 Polynomial.X = 0 := h (by
    simp only [coefficientMap_three_X_zero, map_zero])
  exact originalClass_three_X_nonzero hz

/-- The native complex map is not an isomorphism, detected by its original first component. -/
theorem coefficientMap_not_isIso : ¬ IsIso coefficientMap := by
  intro h
  letI : IsIso coefficientMap := h
  letI : IsIso (coefficientMap.f 1) :=
    (inferInstance : IsIso ((HomologicalComplex.eval (ModuleCat.{1} A)
      (ComplexShape.down ℕ) 1).map coefficientMap))
  have hm : Function.Injective (coefficientMap.f 1).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact coefficientMap_component_not_injective hm

/-- The identity algebra morphism provides a separate, well-typed coefficient control. -/
def identityAlgebraCoefficientMap : complex ⟶
    ((ModuleCat.restrictScalars (RingHom.id A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj complex :=
  algebraPositiveQuotientMap (AlgHom.id ℤ A) coefficientTwo (by
    intro a m
    change (2 : ℤ) • (augmentation a • m) = augmentation a • ((2 : ℤ) • m)
    exact smul_comm (2 : ℤ) (augmentation a) m)

theorem identityAlgebraCoefficientMap_one_X_read :
    readClass ((identityAlgebraCoefficientMap.f 1).hom (originalClass 1 Polynomial.X)) =
      Polynomial.C (2 : R) * Polynomial.X := by
  simpa only [identityAlgebraCoefficientMap, originalClass, word,
    algebraPositiveQuotientMap_f_mk, ModuleCat.Algebra.Hochschild.linearMap_tprod,
    coefficientTwo_up, AlgHom.id_apply, mul_one] using readClass_originalClass 2 Polynomial.X

/-- The original reader distinguishes changing the algebra map from retaining it. -/
theorem coefficientMap_algebra_input_detected :
    readClass ((coefficientMap.f 1).hom (originalClass 1 Polynomial.X)) ≠
      readClass ((identityAlgebraCoefficientMap.f 1).hom (originalClass 1 Polynomial.X)) := by
  intro h
  have hc := congrArg (fun p : A => p.coeff 1) h
  norm_num [coefficientMap_one_X_read, identityAlgebraCoefficientMap_one_X_read] at hc

end PositiveSemilinearPolynomialTests
