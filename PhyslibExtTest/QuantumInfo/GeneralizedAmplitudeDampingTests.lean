/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping

/-!
# Tests for generalized amplitude damping

Endpoint and basis-index checks for the channel and a one-message code.
-/

namespace PhyslibExtTest.QuantumInfo.GeneralizedAmplitudeDamping

open PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping
open Matrix

noncomputable section

/-- Parameters with no damping and zero excitation. -/
private def noDamping : Parameters := ⟨0, 0, by simp, by simp⟩

/-- Parameters for complete downward damping. -/
private def down : Parameters := ⟨1, 0, by simp, by simp⟩

/-- Parameters for complete upward damping. -/
private def up : Parameters := ⟨1, 1, by simp, by simp⟩

example : noDamping.kraus 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Parameters.kraus, noDamping, Matrix.one_apply]

example : down.kraus 1 = Matrix.single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Parameters.kraus, down, Matrix.single_apply]

example : up.kraus 3 = Matrix.single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Parameters.kraus, up, Matrix.single_apply]

-- Distinct jumps at the two sites probe the indexing and the input/output orientation.
example (p : Parameters) :
    p.tensorKraus ![1, 3] (![0, 1] : Basis 2) ![1, 0] =
      (Real.sqrt (p.γ * (1 - p.ν)) * Real.sqrt (p.γ * p.ν) : ℂ) := by
  norm_num [Parameters.tensorKraus, Parameters.kraus, Fin.prod_univ_two]

-- The empty tensor acts on the one-dimensional matrix algebra as the identity.
example (p : Parameters) (A : Matrix (Basis 0) (Basis 0) ℂ) : (p.channel 0).map A = A := by
  rw [p.channel_map]
  have h (r : Fin 0 → Fin 4) : p.tensorKraus r = (1 : Matrix (Basis 0) (Basis 0) ℂ) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst j
    simp [Parameters.tensorKraus]
  simp [h]

/-- The decoder always returns the unique message, and its sole effect is the identity. -/
private def oneMessage (n : ℕ) : Code n where
  messages := 1
  messages_pos := Nat.one_pos
  encoding := fun _ ↦ MState.uniform
  decoding :=
    { mats := fun _ ↦ 1
      nonneg := fun _ ↦ zero_le_one
      normalized := by simp }

example (p : Parameters) (n : ℕ) : p.averageError (oneMessage n) = 0 := by
  let dist : ProbDistribution (Fin 1) :=
    (oneMessage n).decoding.measure (p.channel n (MState.uniform : MState (Basis n)))
  have h := dist.normalized
  rw [Fin.sum_univ_one] at h
  change 1 - (∑ a : Fin 1, (dist a : ℝ)) / ((1 : ℕ) : ℝ) = 0
  rw [Fin.sum_univ_one, h]
  norm_num

-- With two identical input states, any collective decoder has uniform-message error one half.
example (p : Parameters) (n : ℕ) (ρ : MState (Basis n)) (D : POVM (Fin 2) (Basis n)) :
    p.averageError (⟨2, by decide, fun _ ↦ ρ, D⟩ : Code n) = 1 / 2 := by
  change 1 - (∑ a : Fin 2, (D.measure (p.channel n ρ) a : ℝ)) / ((2 : ℕ) : ℝ) = 1 / 2
  rw [(D.measure (p.channel n ρ)).normalized]
  norm_num

end

end PhyslibExtTest.QuantumInfo.GeneralizedAmplitudeDamping
