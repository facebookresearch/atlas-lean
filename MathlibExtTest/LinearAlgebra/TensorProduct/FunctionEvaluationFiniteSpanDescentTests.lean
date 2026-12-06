/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteSpanDescent
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Finite-span descent for a torsion module over the integers

Use the faithfully flat rank-two extension to the integer dual numbers. A function
on the naturals with values in the nonfree module `ZMod 2` has a literal tensor
presentation after scalar extension, and its two values remain distinct there.
-/

open scoped DualNumber TensorProduct

noncomputable section

namespace FunctionEvaluationFiniteSpanDescentTest

private abbrev B := ℤ[ε]
private abbrev M := ZMod 2

private def dualOfPair : (ℤ × ℤ) ≃ₗ[ℤ] B where
  toFun p := (p : TrivSqZeroExt ℤ ℤ)
  invFun z := (z.fst, z.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance : Module.Free ℤ B :=
  Module.Free.of_basis ((Module.Basis.finTwoProd ℤ).map dualOfPair)

example : (ε : B) ≠ 0 := by
  intro h
  have he : (1 : ℤ) = 0 := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero he

example : ¬ Module.Free ℤ M := by
  intro h
  let _ := h
  have ht : (2 : ℤ) • (1 : M) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact ZMod.natCast_self 2
  exact one_ne_zero ((smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp ht)

private def values (n : ℕ) : M := if n = 0 then 1 else 0

private def extended (n : ℕ) : B ⊗[ℤ] M := (1 : B) ⊗ₜ[ℤ] values n

private theorem extended_range :
    extended ∈ (TensorProduct.piScalarRightHom B B (B ⊗[ℤ] M) ℕ).range := by
  refine ⟨((1 : B) ⊗ₜ[ℤ] (1 : M)) ⊗ₜ[B] (fun n ↦ if n = 0 then 1 else 0), ?_⟩
  funext n
  rw [TensorProduct.piScalarRightHom_tmul]
  by_cases h : n = 0 <;> simp [extended, values, h]

example : values ∈ (TensorProduct.piScalarRightHom ℤ ℤ M ℕ).range :=
  (TensorProduct.mem_range_piScalarRightHom_iff_baseChange B values).mpr extended_range

example : extended 0 = (1 : B) ⊗ₜ[ℤ] (1 : M) ∧ extended 7 = 0 ∧
    extended 0 ≠ extended 7 := by
  refine ⟨rfl, by simp [extended, values], ?_⟩
  intro h
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℤ) (B := B) M
  have hv := hinj h
  exact one_ne_zero (show (1 : M) = 0 from hv)

end FunctionEvaluationFiniteSpanDescentTest
