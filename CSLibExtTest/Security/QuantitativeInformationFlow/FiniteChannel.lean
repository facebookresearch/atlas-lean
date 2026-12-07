/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Security.QuantitativeInformationFlow.FiniteChannel
import CSLibExt.Security.QuantitativeInformationFlow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Concrete tests of finite information-theoretic channels -/

namespace Cslib.Security.QuantitativeInformationFlow.Tests

open Convexity FiniteChannel
open scoped BigOperators

private noncomputable def noisyMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 0, 1 / 4, 3 / 4]

private noncomputable def noisy : FiniteChannel (Fin 2) (Fin 3) :=
  ofMatrix noisyMatrix
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [noisyMatrix])
    (by intro x; fin_cases x <;> norm_num [noisyMatrix, Fin.sum_univ_succ])

private noncomputable def decoderMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 1 / 2, 1 / 2; 0, 1]

private noncomputable def decoder : FiniteChannel (Fin 3) (Fin 2) :=
  ofMatrix decoderMatrix
    (by intro y z; fin_cases y <;> fin_cases z <;> norm_num [decoderMatrix])
    (by intro y; fin_cases y <;> norm_num [decoderMatrix, Fin.sum_univ_two])

-- The second row has probabilities 0, 1/4, 3/4 in the given column order.
example : (noisy.toPMF 1 0).toReal = 0 ∧ (noisy.toPMF 1 1).toReal = 1 / 4 ∧
    (noisy.toPMF 1 2).toReal = 3 / 4 := by
  norm_num [noisy, noisyMatrix]

example : (∑ y, noisy.matrix 1 y) = 1 ∧ noisy.matrix 1 2 ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [noisy, noisyMatrix, Fin.sum_univ_succ, Set.mem_Icc]

-- An empty output alphabet is impossible, but a singleton output can receive all the mass.
example : IsEmpty (FiniteChannel (Fin 2) (Fin 0)) :=
  ⟨fun C ↦ C.nonempty_output.elim isEmptyElim⟩

example : ∃ C : FiniteChannel (Fin 2) Unit, ∀ x, (C.toPMF x ()).toReal = 1 := by
  refine ⟨⟨fun _ ↦ StdSimplex.single ()⟩, fun x ↦ ?_⟩
  rw [toPMF_apply_toReal, matrix_apply]
  simp

private def output (x : Fin 2) : Fin 3 := if x = 0 then 2 else 0

private noncomputable def deterministicMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  fun x y ↦ if y = output x then 1 else 0

private noncomputable def deterministic : FiniteChannel (Fin 2) (Fin 3) :=
  ofMatrix deterministicMatrix
    (by intro x y; simp only [deterministicMatrix]; split_ifs <;> norm_num)
    (by intro x; simp [deterministicMatrix])

private noncomputable def fromRows : FiniteChannel (Fin 2) (Fin 3) where
  row x := StdSimplex.single (output x)

private theorem fromRows_entry (x : Fin 2) (y : Fin 3) :
    fromRows.matrix x y = if y = output x then 1 else 0 := by
  rw [matrix_apply]
  simp [fromRows, Finsupp.single_apply, eq_comm]

-- The row constructor sends input 0 to column 2 and input 1 to column 0.
example : fromRows.matrix = !![0, 0, 1; 1, 0, 0] := by
  apply Matrix.ext
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [fromRows_entry, output]

-- The independently constructed row and matrix presentations give the same channel.
example : fromRows = deterministic := by
  apply FiniteChannel.ext
  intro x y
  rw [fromRows_entry, deterministic, matrix_ofMatrix, deterministicMatrix]

-- Rebuilding a channel from its matrix recovers the channel itself.
example (C : FiniteChannel (Fin 2) (Fin 3)) :
    ofMatrix C.matrix (fun x y ↦ (C.matrix_apply_mem_Icc x y).1) C.sum_matrix_apply = C :=
  matrix_injective (matrix_ofMatrix _ _ _)

-- Introduce determinism by checking entries. Then check the actual unique output of row 0.
example : fromRows.IsDeterministic ∧ ∃! y : Fin 3, fromRows.matrix 0 y ≠ 0 := by
  refine ⟨(isDeterministic_iff _).mpr fun x y ↦ ?_, ?_⟩
  · rw [fromRows_entry]
    split_ifs <;> simp
  · refine ⟨2, by norm_num [fromRows_entry, output], fun y hy ↦ ?_⟩
    fin_cases y <;> first | rfl | norm_num [fromRows_entry, output] at hy

example : ¬ noisy.IsDeterministic := by
  intro h
  have hentry := (isDeterministic_iff _).mp h 0 1
  simp only [noisy, matrix_ofMatrix] at hentry
  norm_num [noisyMatrix] at hentry

-- Table multiplication gives [3/4, 1/4; 1/8, 7/8]. In particular, the two rows differ.
example : (noisy.cascade decoder).matrix = !![3 / 4, 1 / 4; 1 / 8, 7 / 8] := by
  rw [matrix_cascade]
  apply Matrix.ext
  intro x z
  fin_cases x <;> fin_cases z <;>
    norm_num [noisy, noisyMatrix, decoder, decoderMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

-- The resulting square matrix also belongs to Mathlib's row-stochastic submonoid.
example : (noisy.cascade decoder).matrix ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun x y ↦ ((noisy.cascade decoder).matrix_apply_mem_Icc x y).1,
      (noisy.cascade decoder).sum_matrix_apply⟩

-- This reference joint is supported just at (0,0) and (0,1), each with mass 1/2.
private noncomputable def referenceJoint : PMF (Fin 2 × Fin 3) :=
  PMF.uniformFinset {(0, 0), (0, 1)} (by simp)

private theorem referenceJoint_apply (x : Fin 2) (y : Fin 3) :
    (referenceJoint (x, y)).toReal = if x = 0 ∧ (y = 0 ∨ y = 1) then 1 / 2 else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [referenceJoint, PMF.uniformFinset_apply, Finset.card_insert_of_notMem]

-- Compute the marginal and positive-prior condition directly for this independent reference law.
example : referenceJoint = noisy.joint (PMF.pure 0) := by
  apply (eq_joint_iff _ _ _).mpr
  refine ⟨?_, ?_⟩
  · apply PMF.ext
    intro x
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.toReal_map_fst_apply]
    fin_cases x <;> norm_num [referenceJoint_apply, PMF.pure_apply, Fin.sum_univ_succ]
  · intro x hx y
    fin_cases x
    · fin_cases y <;> norm_num [referenceJoint_apply, noisy, noisyMatrix, PMF.pure_apply]
    · norm_num [PMF.pure_apply] at hx

-- The row at input 1 is zero, even at an output with strictly positive channel probability.
example : ((noisy.joint (PMF.pure 0)) (1, 2)).toReal = 0 := by
  norm_num [joint_apply_toReal, PMF.pure_apply]

-- Under the uniform prior the (1,2) cell has mass (1/2)(3/4) = 3/8.
example : ((noisy.joint (PMF.uniformFintype (Fin 2))) (1, 2)).toReal = 3 / 8 := by
  rw [joint_apply_toReal, uniformFintype_apply_toReal]
  norm_num [noisy, noisyMatrix]

-- The existing leakage API consumes the channel's PMF rows without a separate model.
example : posteriorVulnerability (PMF.uniformFintype (Fin 2)) noisy.toPMF ≤ 3 / 2 := by
  have h := posterior_le_card_mul (PMF.uniformFintype (Fin 2)) noisy.toPMF
  rw [vulnerability_uniformFintype] at h
  norm_num at h
  exact h

end Cslib.Security.QuantitativeInformationFlow.Tests
