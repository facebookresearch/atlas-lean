/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.TensorProduct.ReducedObstruction

/-! # A tensor of reduced domains with a surviving square-zero generator -/

noncomputable section

open Algebra.TensorProduct.ReducedObstruction
open scoped TensorProduct

namespace ReducedObstructionTest

attribute [local instance 2000] zeroAction quadraticAction

local instance (priority := 3000) : Module (Polynomial ℤ) ℤ := zeroAction.toModule
local instance (priority := 3000) : Module (Polynomial ℤ) Factor := quadraticAction.toModule

example : IsDomain (Polynomial ℤ) ∧ IsDomain ℤ ∧ IsDomain Factor :=
  ⟨inferInstance, inferInstance, inferInstance⟩

example : algebraMap (Polynomial ℤ) ℤ Polynomial.X = 0 := Polynomial.aeval_X _
example : algebraMap (Polynomial ℤ) Factor Polynomial.X = MvPolynomial.X () ^ 2 :=
  Polynomial.aeval_X _

example : (tensorX : Tensor) ^ 2 = 0 ∧ tensorX ≠ 0 := ⟨tensorX_sq, tensorX_ne_zero⟩
example : ¬ IsReduced Tensor := not_isReduced_tensor

private def polynomial : Factor := MvPolynomial.C 2 + MvPolynomial.X () + MvPolynomial.X () ^ 2

example : (tensorEquivDual ((3 : ℤ) ⊗ₜ[Polynomial ℤ] polynomial)).fst = 6 := by
  rw [tensorEquivDual_tmul]
  simp [polynomial, epsilon, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, pow_two]
  decide

example : (tensorEquivDual ((3 : ℤ) ⊗ₜ[Polynomial ℤ] polynomial)).snd = 3 := by
  rw [tensorEquivDual_tmul]
  simp [polynomial, epsilon, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, pow_two]
  decide

example : tensorEquivDual.symm epsilon = (1 : ℤ) ⊗ₜ[Polynomial ℤ] MvPolynomial.X () := by
  rw [tensorEquivDual_symm_apply]
  simp [epsilon, tensorX]

private def dual : DualNumber ℤ := TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 3

example : tensorEquivDual.symm dual =
    (2 : ℤ) ⊗ₜ[Polynomial ℤ] (1 : Factor) + (3 : ℤ) • tensorX := by
  rw [tensorEquivDual_symm_apply]
  simp [dual]
  rfl

end ReducedObstructionTest
