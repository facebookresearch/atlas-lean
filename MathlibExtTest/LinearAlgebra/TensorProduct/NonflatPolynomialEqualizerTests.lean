/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.TensorProduct.NonflatPolynomialEqualizer

/-!
# Coefficients of two tensors in the reduced equalizer

The variable lies in the target, with linear coefficient one. The image of the integral
equalizer element `X² - 2X` has linear coefficient zero and quadratic coefficient one.
-/

open scoped TensorProduct
open Polynomial

noncomputable section

namespace NonflatPolynomialEqualizerTests

private abbrev K := ZMod 2
private abbrev A := Polynomial ℤ
private abbrev eval0 : A →ₐ[ℤ] ℤ := aeval (0 : ℤ)
private abbrev eval2 : A →ₐ[ℤ] ℤ := aeval (2 : ℤ)
private abbrev map0 := Algebra.TensorProduct.map (AlgHom.id K K) eval0
private abbrev map2 := Algebra.TensorProduct.map (AlgHom.id K K) eval2
private abbrev comparison := AlgHom.tensorEqualizer K K eval0 eval2

private def targetX : AlgHom.equalizer map0 map2 := ⟨(1 : K) ⊗ₜ[ℤ] (X : A), by
  change map0 ((1 : K) ⊗ₜ[ℤ] (X : A)) = map2 ((1 : K) ⊗ₜ[ℤ] (X : A))
  apply (Algebra.TensorProduct.rid ℤ K K).injective
  simp only [map0, map2, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    aeval_X, Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
  decide⟩

private def source : AlgHom.equalizer eval0 eval2 := ⟨X ^ 2 - C 2 * X, by
  change eval0 (X ^ 2 - C 2 * X) = eval2 (X ^ 2 - C 2 * X)
  norm_num⟩

private def toPolynomial : K ⊗[ℤ] A →ₐ[K] Polynomial K :=
  Algebra.TensorProduct.lift (Polynomial.CAlgHom (R := K) (A := K))
    (Polynomial.mapAlgHom (Algebra.ofId ℤ K)) (fun _ _ ↦ Commute.all _ _)

private theorem pure_coeff (p : A) (n : ℕ) :
    (toPolynomial ((1 : K) ⊗ₜ[ℤ] p)).coeff n = ((p.coeff n : ℤ) : K) := by
  simp only [toPolynomial, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl

/-- Read the linear coefficient of the independently supplied target tensor. -/
example : (toPolynomial targetX.val).coeff 1 = 1 := by
  change (toPolynomial ((1 : K) ⊗ₜ[ℤ] (X : A))).coeff 1 = 1
  rw [pure_coeff, coeff_X_one, Int.cast_one]

/-- The native comparison retains the quadratic coefficient of the integral witness. -/
example : (toPolynomial (comparison ((1 : K) ⊗ₜ[ℤ] source)).val).coeff 1 = 0 ∧
    (toPolynomial (comparison ((1 : K) ⊗ₜ[ℤ] source)).val).coeff 2 = 1 := by
  simp only [AlgHom.coe_tensorEqualizer, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    pure_coeff]
  change (((X ^ 2 - C 2 * X : A).coeff 1 : ℤ) : K) = 0 ∧
    (((X ^ 2 - C 2 * X : A).coeff 2 : ℤ) : K) = 1
  have h₁ : (X ^ 2 - C 2 * X : A).coeff 1 = -2 := by
    norm_num [coeff_X_pow, coeff_C_mul]
  have h₂ : (X ^ 2 - C 2 * X : A).coeff 2 = 1 := by
    norm_num [coeff_X_pow, coeff_C_mul, coeff_X]
  rw [h₁, h₂]
  decide

example : ¬ Function.Surjective comparison := not_surjective_tensorEqualizer_aeval_zero_two

end NonflatPolynomialEqualizerTests
