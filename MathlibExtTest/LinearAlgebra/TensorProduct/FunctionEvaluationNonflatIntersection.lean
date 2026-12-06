/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationNonflatIntersection

/-!
The two source tensors are supported at `true` with distinct scalar values `ε` and `ε + η`.
Both tensor evaluations give the residue of `ε` there. The quotient map to rational dual
numbers detects the surviving first direction.
-/

noncomputable section

open scoped TensorProduct
open TensorEvaluationIntersectionObstruction

namespace FunctionEvaluationNonflatIntersectionTest

private def firstSection : lineAlgebra epsilon :=
  ⟨fun b ↦ if b then epsilon else 0,
    (mem_lineAlgebra _ _).2 (by simp)⟩

private def secondSection : lineAlgebra (epsilon + eta) :=
  ⟨fun b ↦ if b then epsilon + eta else 0,
    (mem_lineAlgebra _ _).2 (by simp)⟩

private def firstTensor : lineAlgebra epsilon ⊗[R] B := firstSection ⊗ₜ[R] 1
private def secondTensor : lineAlgebra (epsilon + eta) ⊗[R] B := secondSection ⊗ₜ[R] 1

private theorem eta_killed : Ideal.Quotient.mk coefficientIdeal eta = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self eta)

private theorem first_readback : (lineAlgebra epsilon).tensorEvalPi B firstTensor = common := by
  funext b
  rw [firstTensor, Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
  change Ideal.Quotient.mk coefficientIdeal (firstSection.val b) * (1 : B) = common b
  refine (mul_one (Ideal.Quotient.mk coefficientIdeal (firstSection.val b) : B)).trans ?_
  cases b
  · exact map_zero (Ideal.Quotient.mk coefficientIdeal)
  · rfl

private theorem second_readback :
    (lineAlgebra (epsilon + eta)).tensorEvalPi B secondTensor = common := by
  funext b
  rw [secondTensor, Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
  change Ideal.Quotient.mk coefficientIdeal (secondSection.val b) * (1 : B) = common b
  refine (mul_one (Ideal.Quotient.mk coefficientIdeal (secondSection.val b) : B)).trans ?_
  cases b
  · exact map_zero (Ideal.Quotient.mk coefficientIdeal)
  · change Ideal.Quotient.mk coefficientIdeal (epsilon + eta) =
      Ideal.Quotient.mk coefficientIdeal epsilon
    rw [map_add, eta_killed, add_zero]

private def projectDirection : R →+* TrivSqZeroExt ℚ ℚ :=
  (TrivSqZeroExt.map (LinearMap.fst ℚ ℚ ℚ)).toRingHom

private def readQuotient : B →+* TrivSqZeroExt ℚ ℚ :=
  Ideal.Quotient.lift coefficientIdeal projectDirection (by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul]
    have hz : projectDirection eta = 0 := by simp [projectDirection, eta]
    rw [hz, mul_zero])

example : readQuotient ((lineAlgebra epsilon).tensorEvalPi B firstTensor false) = 0 := by
  rw [first_readback]
  exact map_zero readQuotient

example : readQuotient ((lineAlgebra (epsilon + eta)).tensorEvalPi B secondTensor true) =
    TrivSqZeroExt.inr 1 := by
  rw [second_readback]
  change projectDirection epsilon = _
  simp [projectDirection, epsilon]

example : ((lineAlgebra epsilon ⊓ lineAlgebra (epsilon + eta)).tensorEvalPi B).range ≠
    ((lineAlgebra epsilon).tensorEvalPi B).range ⊓
      ((lineAlgebra (epsilon + eta)).tensorEvalPi B).range := by
  intro h
  apply nonflat_intersection_obstruction.2.2.2.2
  rw [h]
  exact ⟨⟨firstTensor, first_readback⟩, ⟨secondTensor, second_readback⟩⟩

end FunctionEvaluationNonflatIntersectionTest
