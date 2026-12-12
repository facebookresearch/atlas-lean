/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFaithfullyFlatDescent
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Base-changed evaluations over the integer dual numbers

The dual numbers are free of rank two over the integers. One point evaluation
reads a nonzero scalar term, and another reads a nonzero nilpotent term.
-/

open scoped DualNumber TensorProduct
open TensorProduct.AlgebraTensorModule

noncomputable section

namespace FunctionEvaluationFaithfullyFlatDescentTest

private abbrev B := ℤ[ε]
private abbrev S : Subalgebra ℤ (Bool → ℤ) := ⊤

private def dualOfPair : (ℤ × ℤ) ≃ₗ[ℤ] B where
  toFun p := (p : TrivSqZeroExt ℤ ℤ)
  invFun z := (z.fst, z.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance : Module.Free ℤ B :=
  Module.Free.of_basis ((Module.Basis.finTwoProd ℤ).map dualOfPair)

example : Module.FaithfullyFlat ℤ B := inferInstance

example : (ε : B) ≠ 0 := by
  intro h
  have he : (1 : ℤ) = 0 := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero he

private def atLeft : S := ⟨fun x ↦ if x then 0 else 1, trivial⟩
private def atRight : S := ⟨fun x ↦ if x then 1 else 0, trivial⟩

private abbrev readout := Algebra.TensorProduct.rid ℤ B B

private def sample : (B ⊗[ℤ] S) ⊗[B] (B ⊗[ℤ] ℤ) :=
  (((1 : B) ⊗ₜ[ℤ] atLeft) ⊗ₜ[B] ((1 : B) ⊗ₜ[ℤ] (2 : ℤ))) +
    (((ε : B) ⊗ₜ[ℤ] atRight) ⊗ₜ[B] ((1 : B) ⊗ₜ[ℤ] (3 : ℤ)))

private theorem eval_false :
    readout (S.tensorEvalBaseChange B ℤ false sample) = (2 : ℤ) • (1 : B) := by
  rw [sample, map_add, S.tensorEvalBaseChange_tmul, S.tensorEvalBaseChange_tmul, map_add,
    Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul]
  simp [atLeft, atRight]

private theorem eval_true :
    readout (S.tensorEvalBaseChange B ℤ true sample) = (3 : ℤ) • (ε : B) := by
  rw [sample, map_add, S.tensorEvalBaseChange_tmul, S.tensorEvalBaseChange_tmul, map_add,
    Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul]
  simp [atLeft, atRight]

example : (readout (S.tensorEvalBaseChange B ℤ false sample)).fst = 2 ∧
    (readout (S.tensorEvalBaseChange B ℤ false sample)).snd = 0 ∧
    (readout (S.tensorEvalBaseChange B ℤ true sample)).fst = 0 ∧
    (readout (S.tensorEvalBaseChange B ℤ true sample)).snd = 3 := by
  rw [eval_false, eval_true]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : S.tensorEvalBaseChange B ℤ false sample ≠ S.tensorEvalBaseChange B ℤ true sample := by
  intro h
  have he := congrArg (fun t ↦ (readout t).fst) h
  rw [eval_false, eval_true] at he
  exact (by decide : (2 : ℤ) ≠ 0) he

private def original : S ⊗[ℤ] ℤ := atRight ⊗ₜ[ℤ] (3 : ℤ)

-- The square preserves the new scalar while evaluating the original function tensor.
example : (readout (S.tensorEvalBaseChange B ℤ true
    (distribBaseChange ℤ B S ℤ ((ε : B) ⊗ₜ[ℤ] original)))).snd = 3 := by
  rw [S.tensorEvalBaseChange_distribBaseChange_tmul, Algebra.TensorProduct.rid_tmul,
    original, Subalgebra.tensorEval_tmul]
  rfl

end FunctionEvaluationFaithfullyFlatDescentTest
