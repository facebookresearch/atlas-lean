/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteSampling
import Mathlib.Algebra.DualNumber

/-!
The algebra of rational-valued functions on `ℕ` constant on the even and odd blocks
is sampled at `2` and `3`. With dual-number coefficients the two entries have different
body and nilpotent parts. The reconstruction of prescribed sample data is a sum of two
indicator tensors.
-/

noncomputable section

open scoped DualNumber TensorProduct

namespace FunctionEvaluationFiniteSamplingTest

private def block (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

private def blockPullback : (Fin 2 → ℚ) →ₐ[ℚ] (ℕ → ℚ) :=
  AlgHom.pi fun n ↦ Pi.evalAlgHom ℚ (fun _ : Fin 2 ↦ ℚ) (block n)

private abbrev S := blockPullback.range
private abbrev D := ℚ[ε]

local instance : FiniteDimensional ℚ S :=
  Module.Finite.of_surjective blockPullback.rangeRestrict.toLinearMap
    blockPullback.rangeRestrict_surjective

private def points : Fin 2 → ℕ := ![2, 3]

private def recover : (Fin 2 → ℚ) →ₗ[ℚ] S := blockPullback.rangeRestrict.toLinearMap

private theorem recover_leftInverse :
    Function.LeftInverse recover (fun f : S ↦ fun i ↦ f.val (points i)) := by
  intro f
  obtain ⟨g, rfl⟩ := blockPullback.rangeRestrict_surjective f
  change blockPullback.rangeRestrict (fun i ↦ g (block (points i))) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private def indicator (i : Fin 2) : S := recover (Pi.single i 1)

private theorem indicator_val (i : Fin 2) (n : ℕ) :
    (indicator i).val n = (Pi.single i 1 : Fin 2 → ℚ) (block n) := rfl

private def separateTensor : S ⊗[ℚ] D := indicator 0 ⊗ₜ 1 + indicator 1 ⊗ₜ ε

private def prescribed : Fin 2 → D :=
  Pi.single (0 : Fin 2) (1 : D) + Pi.single (1 : Fin 2) (ε : D)

private theorem even_read : S.tensorEvalPi D separateTensor (points 0) = 1 := by
  simp [separateTensor, indicator_val, points, block]

private theorem odd_read : S.tensorEvalPi D separateTensor (points 1) = ε := by
  simp [separateTensor, indicator_val, points, block]

example : S.tensorEvalPi D separateTensor (points 0) ≠
    S.tensorEvalPi D separateTensor (points 1) := by
  rw [even_read, odd_read]
  intro h
  have he := congrArg TrivSqZeroExt.fst h
  simp at he

example : (S.tensorEvalPi D separateTensor (points 1)) ^ 2 = 0 := by
  rw [odd_read]
  simp [pow_two]

example : (fun i ↦ S.tensorEvalPi D separateTensor (points i)) = prescribed := by
  funext i
  fin_cases i
  · simpa [prescribed, Pi.single_apply] using even_read
  · simpa [prescribed, Pi.single_apply] using odd_read

example : S.tensorSampleRecovery recover prescribed = separateTensor := by
  rw [prescribed, map_add, S.tensorSampleRecovery_single, S.tensorSampleRecovery_single]
  rfl

example (z : S ⊗[ℚ] D) :
    S.tensorSampleRecovery recover (fun i ↦ S.tensorEvalPi D z (points i)) = z :=
  S.tensorSampleRecovery_eval points recover recover_leftInverse z

example : ∃ (n : ℕ) (sample : Fin n → ℕ) (r : (Fin n → ℚ) →ₗ[ℚ] S),
    Function.LeftInverse r (fun f : S ↦ fun i ↦ f.val (sample i)) :=
  S.exists_finite_sample_leftInverse

end FunctionEvaluationFiniteSamplingTest
