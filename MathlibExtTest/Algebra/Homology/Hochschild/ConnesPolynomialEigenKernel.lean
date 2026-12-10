/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.EulerianWeightEigenKernels
import MathlibExt.Algebra.Homology.Hochschild.PolynomialEulerianWeights
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The polynomial generator under actual Connes eigen-kernel transport

Over `ℚ[X]`, the degree-zero class of `X` maps under the actual Connes operator to
the nonzero degree-one class decoded as `dX`. The Eulerian weight operators in these
two degrees are zero and identity. The client therefore detects omission of the
translation by one in the affine relation, and tests the native kernel inclusion law.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.PolynomialDiagonal
open scoped TensorProduct BigOperators

namespace ConnesPolynomialEigenKernel

local notation "A" => MvPolynomial Unit ℚ
local notation "Q" => ModuleCat.Algebra.Hochschild.quotientCarrier ℚ A
local notation "V" => Unit →₀ ℚ
local notation "Ω" => KaehlerDifferential ℚ A
local notation "K" => Symmetric.normalizedChainComplex ℚ A A

def generator : A := MvPolynomial.X ()

def degreeZeroChain : K.X 0 :=
  generator ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 0 => (Fin.elim0 i : Q))

theorem degreeZeroChain_cycle : (K.sc 0).g degreeZeroChain = 0 := by
  change (K.d 0 0).hom degreeZeroChain = 0
  rw [K.shape 0 0 (by decide)]
  rfl

def generatorClass : K.homology 0 :=
  HomologicalComplex.moduleCatCycleClass K 0 degreeZeroChain degreeZeroChain_cycle

def differentialCoordinates : A ⊗[ℚ] (⋀[ℚ]^1 V) :=
  1 ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 1 (fun _ : Fin 1 => Finsupp.single () (1 : ℚ))

def differentialClass : K.homology 1 :=
  normalizedPolynomialExteriorClass ℚ Unit A 1 differentialCoordinates

theorem differential_representative :
    normalizedPolynomialSignedRepresentative ℚ Unit A 1 differentialCoordinates =
      1 ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
        (fun _ : Fin 1 => (unitSubmodule ℚ A).mkQ generator) := by
  letI : Unique (Equiv.Perm (Fin 1)) :=
    { default := 1, uniq := fun π => by ext i; exact Subsingleton.elim _ _ }
  have hFull : polynomialSignedRepresentative ℚ Unit A 1 differentialCoordinates =
      1 ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => generator) := by
    simpa only [polynomialSignedRepresentative, differentialCoordinates,
      Finset.univ_unique, Finset.sum_singleton, Equiv.Perm.sign_one, Int.cast_one,
      one_smul, generator] using
      polynomialAntisymmetricCoefficientMap_free_basis ℚ Unit A 1 (1 : A)
        (fun _ : Fin 1 => ())
  rw [normalizedPolynomialSignedRepresentative, hFull]
  rw [Symmetric.normalizationProjection,
    ModuleCat.Algebra.Hochschild.normalizationProjection_f]
  exact normalizationLevelMap_tmul_tprod ℚ A A 1 1 (fun _ : Fin 1 => generator)

theorem actualConnes_chain_value :
    Symmetric.regularNormalizedConnes ℚ A 0 degreeZeroChain =
      normalizedPolynomialSignedRepresentative ℚ Unit A 1 differentialCoordinates := by
  rw [differential_representative]
  change (Symmetric.regularNormalizedConnes ℚ A 0).hom degreeZeroChain = _
  rw [Symmetric.regularNormalizedConnes_hom]
  exact NonUnital.normalizedBoundary_zero_tprod ℚ A generator

theorem actualConnes_class_value :
    Symmetric.regularNormalizedConnesHomology ℚ A 0 generatorClass = differentialClass := by
  rw [generatorClass, Symmetric.regularNormalizedConnesHomology_cycle]
  rw [actualConnes_chain_value]
  exact (normalizedPolynomialExteriorClass_eq_cycle ℚ Unit A 1 differentialCoordinates).symm

def decodeDifferential (z : K.homology 1) : Ω :=
  exteriorPower.oneEquiv A Ω
    ((TensorProduct.lid A (⋀[A]^1 Ω))
      (normalizedPolynomialDifferentialFormEquiv ℚ Unit A 1 z))

theorem decode_differentialClass :
    decodeDifferential differentialClass = KaehlerDifferential.D ℚ A generator := by
  unfold decodeDifferential differentialClass differentialCoordinates
  rw [normalizedPolynomialExteriorClass_coordinates,
    KaehlerDifferential.mvPolynomialCoefficientExteriorEquiv_tmul_basis]
  simp [generator]

def decodeScalar (z : K.homology 1) : ℚ :=
  (KaehlerDifferential.mvPolynomialBasis ℚ Unit).repr (decodeDifferential z) ()

theorem decode_actualConnes :
    decodeScalar (Symmetric.regularNormalizedConnesHomology ℚ A 0 generatorClass) = 1 := by
  rw [actualConnes_class_value]
  unfold decodeScalar
  rw [decode_differentialClass]
  simp [generator]

theorem actualConnes_class_ne_zero :
    Symmetric.regularNormalizedConnesHomology ℚ A 0 generatorClass ≠ 0 := by
  intro h
  have he := decode_actualConnes
  rw [h] at he
  simpa [decodeScalar, decodeDifferential] using he

theorem weight_zero : Symmetric.normalizedEulerianHomologyWeight ℚ A 0 = 0 := by
  apply End.ext
  simp [Symmetric.normalizedEulerianHomologyWeight, Fin.sum_univ_succ]

theorem weight_one : Symmetric.normalizedEulerianHomologyWeight ℚ A 1 = 1 := by
  apply End.ext
  simp [Symmetric.normalizedEulerianHomologyWeight, Fin.sum_univ_succ,
    normalizedPolynomialEulerianHomologyProjector]

-- The actual nonzero class rules out forgetting the translation by one.
theorem actualConnes_not_unshifted :
    ¬ (Symmetric.regularNormalizedConnesHomology ℚ A 0 ≫
          (Symmetric.normalizedEulerianHomologyWeight ℚ A 1).asHom =
        (Symmetric.normalizedEulerianHomologyWeight ℚ A 0).asHom ≫
          Symmetric.regularNormalizedConnesHomology ℚ A 0) := by
  intro h
  have hB : Symmetric.regularNormalizedConnesHomology ℚ A 0 = 0 := by
    simpa [weight_zero, weight_one] using h
  apply actualConnes_class_ne_zero
  simp [hB]

local notation "F0" =>
  ((Symmetric.normalizedEulerianHomologyWeight ℚ A 0 - (0 : ℚ) • 1) ^ 1).asHom
local notation "F1" =>
  ((Symmetric.normalizedEulerianHomologyWeight ℚ A 1 - (1 : ℚ) • 1) ^ 1).asHom

def generatorKernel : kernel F0 :=
  (ModuleCat.kernelIsoKer F0).inv
    ⟨generatorClass, by
      change F0.hom generatorClass = 0
      simp [weight_zero]⟩

theorem generatorKernel_ι : (kernel.ι F0) generatorKernel = generatorClass := by
  have h := ConcreteCategory.congr_hom (ModuleCat.kernelIsoKer_inv_kernel_ι F0)
    (⟨generatorClass, by
      change F0.hom generatorClass = 0
      simp [weight_zero]⟩ : F0.hom.ker)
  simpa [generatorKernel, ModuleCat.hom_comp, LinearMap.comp_apply] using h

theorem transported_generator_decoded :
    decodeScalar ((kernel.ι F1)
      (Symmetric.normalizedEulerianConnesEigenKernel ℚ A 0 0 1 generatorKernel)) = 1 := by
  have h := ConcreteCategory.congr_hom
    (Symmetric.normalizedEulerianConnesEigenKernel_ι ℚ A 0 0 1) generatorKernel
  have hValue : (kernel.ι F1)
      (Symmetric.normalizedEulerianConnesEigenKernel ℚ A 0 0 1 generatorKernel) =
      Symmetric.regularNormalizedConnesHomology ℚ A 0 generatorClass := by
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, generatorKernel_ι] using h
  rw [hValue]
  exact decode_actualConnes

theorem transported_generator_ne_zero :
    Symmetric.normalizedEulerianConnesEigenKernel ℚ A 0 0 1 generatorKernel ≠ 0 := by
  intro h
  have he := transported_generator_decoded
  rw [h] at he
  simpa [decodeScalar, decodeDifferential] using he

end ConnesPolynomialEigenKernel
