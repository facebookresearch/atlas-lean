/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricEulerianProperNormalization
import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper Eulerian sections and polynomial algebra naturality

Over rational polynomials, the degree-one proper quotient section returns
the original coefficient-three word. The map of coefficient forms along
X ↦ X² sends the word 3⊗dX to 3⊗d(X²). Native polynomial differentiation
reads the latter as 6X, so this actual image is nonzero.
-/

noncomputable section
open scoped TensorProduct
open ModuleCat.Algebra.Hochschild.Symmetric
namespace EulerianFormAlgebraNaturalityTests
private abbrev A := Polynomial ℚ
private abbrev rawWord : A ⊗[ℚ] TensorPower ℚ 1 A :=
  (3 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A))

example :
    algebraPositiveEulerianSectionLevel ℚ A A 1
      ((algebraPositiveRelations ℚ A A 1).mkQ rawWord) = rawWord := by
  rw [algebraPositiveEulerianSectionLevel_mkQ]
  have hker : LinearMap.ker (algebraFirstEulerianOperator ℚ A A 1) = ⊥ :=
    (algebraPositiveRelations_eq_firstEulerianKernel ℚ A A 1).symm.trans
      (algebraPositiveRelations_low ℚ A A 1 (by decide))
  have hinj := LinearMap.ker_eq_bot.mp hker
  have hfixed :
      algebraFirstEulerianOperator ℚ A A 1
        (algebraFirstEulerianOperator ℚ A A 1 rawWord) =
      algebraFirstEulerianOperator ℚ A A 1 rawWord := by
    simpa only [LinearMap.comp_apply] using
      DFunLike.congr_fun (algebraFirstEulerianOperator_idempotent ℚ A A 1) rawWord
  exact hinj hfixed

private def g : A →ₐ[ℚ] A := Polynomial.aeval ((Polynomial.X : A) ^ 2)
private abbrev f : A →ₗ[ℚ] A := g.toLinearMap
private lemma compatible (a m : A) : f (a • m) = g a • f m := by
  change g (a * m) = g a * g m
  exact map_mul g a m
private lemma g_X : g (Polynomial.X : A) = (Polynomial.X : A) ^ 2 :=
  Polynomial.aeval_X _
private lemma f_three : f (3 : A) = (3 : A) := by
  change g (3 : A) = (3 : A)
  exact map_ofNat g 3

private def read : A ⊗[A] (⋀[A]^1 (KaehlerDifferential ℚ A)) →ₗ[A] A :=
  (Polynomial.mkDerivation ℚ (1 : A)).liftKaehlerDifferential.comp
    ((exteriorPower.oneEquiv A (KaehlerDifferential ℚ A)).toLinearMap.comp
      (TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential ℚ A))).toLinearMap)

private lemma read_word (m a : A) :
    read (m ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D ℚ A a)) =
      m * Polynomial.mkDerivation ℚ (1 : A) a := by
  change (Polynomial.mkDerivation ℚ (1 : A)).liftKaehlerDifferential
    ((exteriorPower.oneEquiv A (KaehlerDifferential ℚ A)).toLinearMap
      ((TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential ℚ A))).toLinearMap
        (m ⊗ₜ[A] exteriorPower.ιMulti A 1
          (fun _ : Fin 1 => KaehlerDifferential.D ℚ A a)))) = _
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
    exteriorPower.oneEquiv_ιMulti, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul]

private def image : A ⊗[A] (⋀[A]^1 (KaehlerDifferential ℚ A)) :=
  coefficientFormAlgebraLinearMap g f compatible 1
    ((3 : A) ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D ℚ A Polynomial.X))

private lemma image_word :
    image = f (3 : A) ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D ℚ A (g Polynomial.X)) :=
  coefficientFormAlgebraLinearMap_differentialWord g f compatible 1 (3 : A)
    (fun _ : Fin 1 => (Polynomial.X : A))

example : read image = (6 : A) * Polynomial.X ∧ image ≠ 0 := by
  have hderiv :
      Polynomial.mkDerivation ℚ (1 : A) ((Polynomial.X : A) ^ 2) =
        (2 : A) * Polynomial.X := by
    rw [pow_two, Derivation.leibniz]
    simp only [Polynomial.mkDerivation_X, smul_eq_mul, mul_one, two_mul]
  have hv : read image = (6 : A) * Polynomial.X := by
    rw [image_word, read_word, f_three, g_X, hderiv]
    ring
  refine ⟨hv, ?_⟩
  intro h
  have bad := congrArg read h
  simp only [hv, map_zero] at bad
  exact (mul_ne_zero (by norm_num : (6 : A) ≠ 0) Polynomial.X_ne_zero) bad
end EulerianFormAlgebraNaturalityTests
