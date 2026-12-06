/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteProjectiveAscent
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Ascent over the integer dual numbers

On the infinite point type `ℕ`, independently compare the extended point maps and the
finite-projective product comparison. The readings at zero and seven are `2` and
`3 ε`, respectively, under the right tensor unitor.
-/

open scoped DualNumber TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange distribBaseChange_tmul)

noncomputable section

namespace FunctionEvaluationFiniteProjectiveAscentTest

private abbrev B := ℤ[ε]
private abbrev S : Subalgebra ℤ (ℕ → ℤ) := ⊤

local instance (priority := 2000) : AddCommMonoid B :=
  (inferInstance : CommSemiring B).toAddCommMonoid
local instance (priority := 2000) : Module ℤ B := Algebra.toModule
local instance (priority := 2000) : Module ℤ S := Algebra.toModule
local instance (priority := 2000) : Module ℤ (S ⊗[ℤ] ℤ) := TensorProduct.instModule

private def dualOfPair : (ℤ × ℤ) ≃ₗ[ℤ] B where
  toFun p := (p : TrivSqZeroExt ℤ ℤ)
  invFun z := (z.fst, z.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def basis : Module.Basis (Fin 2) ℤ B := (Module.Basis.finTwoProd ℤ).map dualOfPair

local instance : Module.Free ℤ B := Module.Free.of_basis basis
local instance : Module.Finite ℤ B := Module.Finite.of_basis basis

private def atZero : S := ⟨fun n ↦ if n = 0 then 1 else 0, trivial⟩
private def offZero : S := ⟨fun n ↦ if n = 0 then 0 else 1, trivial⟩

private def original : B ⊗[ℤ] (S ⊗[ℤ] ℤ) :=
  (1 : B) ⊗ₜ[ℤ] (atZero ⊗ₜ[ℤ] (2 : ℤ)) + (ε : B) ⊗ₜ[ℤ] (offZero ⊗ₜ[ℤ] (3 : ℤ))

private def extended : (B ⊗[ℤ] S) ⊗[B] (B ⊗[ℤ] ℤ) :=
  ((1 : B) ⊗ₜ[ℤ] atZero) ⊗ₜ[B] ((1 : B) ⊗ₜ[ℤ] (2 : ℤ)) +
    ((ε : B) ⊗ₜ[ℤ] offZero) ⊗ₜ[B] ((1 : B) ⊗ₜ[ℤ] (3 : ℤ))

private theorem distrib_original : distribBaseChange ℤ B S ℤ original = extended := by
  rw [original, map_add, distribBaseChange_tmul, distribBaseChange_tmul]
  rfl

private abbrev comparison := TensorProduct.piRightFiniteFactor ℤ (fun _ : ℕ ↦ ℤ) B
private abbrev readout := Algebra.TensorProduct.rid ℤ B B
private def expected (n : ℕ) : B := if n = 0 then (2 : ℤ) • (1 : B) else (3 : ℤ) • (ε : B)

-- The point maps are computed on the explicit sum in the two extended factors.
private theorem point_readback (n : ℕ) :
    readout (S.tensorEvalBaseChange B ℤ n extended) = expected n := by
  rw [extended, map_add, S.tensorEvalBaseChange_tmul, S.tensorEvalBaseChange_tmul, map_add,
    Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul]
  by_cases h : n = 0 <;> simp [atZero, offZero, expected, h]

-- This calculation uses the native product comparison and the original evaluations.
private theorem comparison_readback (n : ℕ) :
    readout (comparison ((S.tensorEvalPi ℤ).toLinearMap.baseChange B original) n) = expected n := by
  rw [original, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, map_add,
    Pi.add_apply, TensorProduct.piRightFiniteFactor_apply, TensorProduct.piRightFiniteFactor_apply,
    TensorProduct.piRightHom_tmul, TensorProduct.piRightHom_tmul, map_add,
    Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul]
  change (S.tensorEvalPi ℤ (atZero ⊗ₜ[ℤ] (2 : ℤ)) n) • (1 : B) +
    (S.tensorEvalPi ℤ (offZero ⊗ₜ[ℤ] (3 : ℤ)) n) • (ε : B) = expected n
  by_cases h : n = 0 <;> simp [atZero, offZero, expected, h]

example : (readout (S.tensorEvalBaseChange B ℤ 0 extended)).fst = 2 ∧
    (readout (comparison ((S.tensorEvalPi ℤ).toLinearMap.baseChange B original) 7)).snd = 3 := by
  rw [point_readback, comparison_readback]
  exact ⟨rfl, rfl⟩

-- Both actual paths agree at the point with a nonzero nilpotent value.
example : S.tensorEvalBaseChange B ℤ 7 extended =
    comparison ((S.tensorEvalPi ℤ).toLinearMap.baseChange B original) 7 := by
  apply readout.injective
  exact (point_readback 7).trans (comparison_readback 7).symm

example : (S.tensorEvalBaseChange B ℤ 7) (distribBaseChange ℤ B S ℤ original) ≠ 0 := by
  intro h
  rw [distrib_original] at h
  have hv := congrArg (fun t ↦ (readout t).snd) h
  change (readout (S.tensorEvalBaseChange B ℤ 7 extended)).snd = (readout 0).snd at hv
  rw [point_readback, map_zero] at hv
  exact (by decide : (3 : ℤ) ≠ 0) hv

example : Function.Injective (AlgHom.pi (S.tensorEvalBaseChange B ℤ)) :=
  S.tensorEvalBaseChangePi_injective_of_finite_projective B ℤ
    (S.tensorEvalPi_injective (Module.Free.chooseBasis ℤ ℤ))

end FunctionEvaluationFiniteProjectiveAscentTest
