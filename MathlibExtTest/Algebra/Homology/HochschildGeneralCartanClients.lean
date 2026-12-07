/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedCartan
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HigherNaturality
public import Mathlib.Algebra.Polynomial.Derivative
public meta import Mathlib.Tactic

/-!
# General Cartan homotopy with polynomial derivations

The actual derivative on Z[X] supplies the higher-degree cyclic
transgression. A full first-order cyclic turn has a nonzero Lie defect,
so the signed-face norm proof cannot assume that doubled rotation has
finite order. The client also exercises the exact raw correction,
actual normalized mixed model and general higher naturality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildGeneralCartan

open ModuleCat.Algebra.Hochschild.Cartan
open ModuleCat.Algebra.Hochschild
open MathlibExt.LinearAlgebra

private abbrev A := Polynomial ℤ
private def d : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    ring

private def translation : A →ₐ[ℤ] A := Polynomial.aeval (Polynomial.X + 1)

private theorem translation_derivative (p : A) : translation (d p) = d (translation p) := by
  change (Polynomial.derivative p).comp (Polynomial.X + 1) =
    Polynomial.derivative (p.comp (Polynomial.X + 1))
  rw [Polynomial.derivative_comp]
  simp

private def multiplyWord : NonUnital.chainLevel ℤ A A 3 →ₗ[ℤ] A :=
  (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℤ (Fin 4) A)).comp
    (TensorPower.consEquiv ℤ A 3).toLinearMap

private theorem unitWord_ne_zero :
    word ℤ A 3 1 (fun _ => 1) ≠ 0 := by
  intro h
  have hm := congrArg multiplyWord h
  simpa [multiplyWord, word, TensorPower.consEquiv_tmul,
    PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply] using hm

private theorem lie_word :
    (lieDerivative ℤ A d 3).hom (word ℤ A 3 Polynomial.X (fun _ => 1)) =
      word ℤ A 3 1 (fun _ => 1) := by
  rw [lieDerivative_tprod]
  have hz (i : Fin 3) : PiTensorProduct.tprod ℤ
      (Function.update (fun _ : Fin 3 => (1 : A)) i 0) = 0 :=
    (PiTensorProduct.tprod ℤ).map_coord_zero i (by simp)
  simp only [d, Polynomial.derivative_X, Polynomial.derivative_one, hz,
    TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero]

-- The general construction retains its actual connective components.
example : higherHomotopy ℤ A d 0 = homotopyZero ℤ A d := higherHomotopy_zero ℤ A d

example : higherHomotopy ℤ A d 1 = homotopyOne ℤ A d := higherHomotopy_one ℤ A d

example : higherHomotopy ℤ A d 2 = homotopyTwo ℤ A d := higherHomotopy_two ℤ A d

example : Fintype.card (HomotopyTriangle 3) = 6 := by decide

-- The norm coefficient is the actual higher transgression, with no desired identity as input.
example : CyclicDerivatives.normCoefficient ℤ A d 3 = (transgression ℤ A d 3).hom :=
  CyclicDerivatives.normCoefficient_transgression ℤ A d 3

example : transgression ℤ A d 3 ≫ (𝟙 _ - NonUnital.cyclicMap ℤ A 3) =
    NonUnital.normMap ℤ A 3 ≫ headDerivative ℤ A d 3 - lieDerivative ℤ A d 3 :=
  CyclicDerivatives.transgression_oneSubCycle ℤ A d 3

example : transgression ℤ A d 3 ≫ (NonUnital.bPrimeComplex ℤ A).d 3 2 -
    (NonUnital.bComplex ℤ A).d 3 2 ≫ transgression ℤ A d 2 =
      -(contraction ℤ A d 2 ≫ NonUnital.normMap ℤ A 2) :=
  TransgressionBoundary.identity ℤ A d 2

-- The actual first-order rotation does not have the ordinary finite period.
example : TangentFaces.liftedCycle ℤ A d 3 ^ 4 =
    FirstOrder.lift LinearMap.id (lieDerivative ℤ A d 3).hom :=
  CyclicDerivatives.firstOrder_fullTurn ℤ A d 3

example : TangentFaces.liftedCycle ℤ A d 3 ^ 4 ≠ 1 := by
  intro h
  rw [CyclicDerivatives.firstOrder_fullTurn] at h
  have hs := congrArg Prod.snd (DFunLike.congr_fun h
    (word ℤ A 3 Polynomial.X (fun _ => 1), 0))
  simp only [FirstOrder.lift_snd, map_zero, add_zero, one_apply_eq_self, lie_word] at hs
  exact unitWord_ne_zero hs

-- The exact raw correction and its actual quotient cancellation are retained in higher degree.
example : GeneralCartan.sum ℤ A d 3 =
    lieDerivative ℤ A d 3 + GeneralCartan.correction ℤ A d 3 :=
  GeneralCartan.raw_identity ℤ A d 3

example : GeneralCartan.correction ℤ A d 3 ≫ normalization ℤ A 3 = 0 :=
  GeneralCartan.correction_normalization ℤ A d 3

example : GeneralCartan.sum ℤ A d 3 ≫ normalization ℤ A 3 =
    normalization ℤ A 3 ≫ normalizedLieDerivative ℤ A d 3 :=
  GeneralCartan.normalized_identity_lie ℤ A d 3

-- These identities hold on the actual normalized mixed model, using its native differential.
example (n : ℕ) : NormalizedCartan.sum ℤ A d n = normalizedLieDerivative ℤ A d n :=
  NormalizedCartan.identity ℤ A d n

example (n : ℕ) :
    (NormalizedCartan.mixed ℤ A).B n ≫ FullNormalization.normalizedHigherHomotopy ℤ A d (n + 1) +
      FullNormalization.normalizedHigherHomotopy ℤ A d n ≫ (NormalizedCartan.mixed ℤ A).B (n + 1) = 0 :=
  NormalizedCartan.higher_B ℤ A d n

-- Translation is a genuine nonidentity algebra map and preserves the higher E operator.
example : translation Polynomial.X = Polynomial.X + 1 := by simp [translation]

example : (TensorPower.consLevelMap translation.toLinearMap 4).comp (higherHomotopy ℤ A d 3).hom =
    (higherHomotopy ℤ A d 3).hom.comp (TensorPower.consLevelMap translation.toLinearMap 3) :=
  HigherNaturality.higherHomotopy ℤ translation d d translation_derivative 3

example : (HigherNaturality.normalizedMap ℤ translation 4).comp
    (FullNormalization.normalizedHigherHomotopy ℤ A d 3).hom =
      (FullNormalization.normalizedHigherHomotopy ℤ A d 3).hom.comp
        (HigherNaturality.normalizedMap ℤ translation 3) :=
  HigherNaturality.normalizedHigherHomotopy ℤ translation d d translation_derivative 3

end MathlibExtTest.Algebra.Homology.HochschildGeneralCartan
