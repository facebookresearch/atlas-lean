/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationProjectiveCoefficients
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Tests with an infinitely generated projective coefficient algebra

The integers are a retract of `ℤ × ℤ` under the first projection. Applying the
retract to the finitely supported monomial coefficients makes `ℤ[X]` a projective
module over `ℤ × ℤ`, acting through that first projection. The module is neither
free nor finitely generated over the base.
-/

open scoped TensorProduct
open Polynomial

noncomputable section

namespace FunctionEvaluationProjectiveCoefficientsTest

private abbrev R := ℤ × ℤ
private abbrev B := Polynomial ℤ

local instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra

private def includeFirst : ℤ →ₗ[R] R where
  toFun n := (n, 0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' r _ := Prod.ext rfl (mul_zero r.2).symm

private abbrev projectFirst : R →ₗ[R] ℤ := Algebra.linearMap R ℤ

private theorem splitFirst : projectFirst.comp includeFirst = LinearMap.id := by
  ext n
  rfl

private abbrev coeffs : B ≃ₗ[R] (ℕ →₀ ℤ) := AddMonoidAlgebra.coeffLinearEquiv R

private def sectionMap : B →ₗ[R] (ℕ →₀ R) :=
  (Finsupp.mapRange.linearMap includeFirst).comp coeffs.toLinearMap

private def retractMap : (ℕ →₀ R) →ₗ[R] B :=
  coeffs.symm.toLinearMap.comp (Finsupp.mapRange.linearMap projectFirst)

private theorem split : retractMap.comp sectionMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change coeffs.symm ((Finsupp.mapRange.linearMap projectFirst)
    ((Finsupp.mapRange.linearMap includeFirst) (coeffs x))) = x
  rw [← LinearMap.comp_apply, ← Finsupp.mapRange.linearMap_comp, splitFirst,
    Finsupp.mapRange.linearMap_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply]

local instance : Module.Projective R B := Module.Projective.of_split sectionMap retractMap split

example : ¬ Module.Free R B := by
  intro free
  let _ := free
  have same : ((0, 1) : R) = 0 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := B)
    intro f
    apply coeffs.injective
    ext i
    change (0 : ℤ) * (coeffs f i) = 0 * (coeffs f i)
    rfl
  exact one_ne_zero (congrArg Prod.snd same)

local instance : IsScalarTower R ℤ B where
  smul_assoc r n f := by
    change (r.1 * n) • f = r.1 • (n • f)
    exact mul_smul _ _ _

example : ¬ Module.Finite R B := by
  intro finite
  let _ := finite
  let _ := Module.Finite.of_restrictScalars_finite R ℤ B
  exact Module.Finite.not_linearIndependent_of_infinite (basisMonomials ℤ)
    (basisMonomials ℤ).linearIndependent

private abbrev S : Subalgebra R (Bool → R) := ⊤

private def atLeft : S := ⟨fun x ↦ if x then 0 else 1, trivial⟩
private def atRight : S := ⟨fun x ↦ if x then 1 else 0, trivial⟩

private def sample : S ⊗[R] B := atLeft ⊗ₜ[R] (X : B) + atRight ⊗ₜ[R] (X ^ 3 : B)

private theorem sample_false : S.tensorEvalPi B sample false = X := by
  simp [sample, atLeft, atRight]

private theorem sample_true : S.tensorEvalPi B sample true = X ^ 3 := by
  simp [sample, atLeft, atRight]

example : S.tensorEvalPi B sample false ≠ S.tensorEvalPi B sample true := by
  rw [sample_false, sample_true]
  intro heq
  have h := congrArg (fun p : B ↦ p.coeff 1) heq
  simp [coeff_X_pow] at h

example (z : S ⊗[R] B) (h₀ : S.tensorEvalPi B z false = X)
    (h₁ : S.tensorEvalPi B z true = X ^ 3) : z = sample := by
  apply S.tensorEvalPi_injective_of_projective
  funext x
  cases x
  · exact h₀.trans sample_false.symm
  · exact h₁.trans sample_true.symm

-- The actual evaluation of a tensor mapped into the free module uses the chosen section.
example : S.tensorEvalLinear (ℕ →₀ R) true (sectionMap.lTensor S sample) = sectionMap (X ^ 3) := by
  have h := LinearMap.congr_fun (S.tensorEvalLinear_natural sectionMap true) sample
  simpa only [LinearMap.comp_apply, S.tensorEvalLinear_eq_tensorEval,
    AlgHom.coe_toLinearMap, ← S.tensorEvalPi_apply, sample_true] using h

end FunctionEvaluationProjectiveCoefficientsTest
