/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.QuantumOneTimePad
import Mathlib.Analysis.Complex.Basic

/-!
# The quantum one-time pad (tests)

Single-qubit checks on the distinct pure states `|0⟩⟨0|` and `|1⟩⟨1|`:
decryption at a nontrivial key, the maximally mixed average, independence of
the average across the two states, and the diagonal and off-diagonal entries
of the average.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.QuantumOneTimePad

open Cslib.Crypto.QuantumOneTimePad
open MathlibExt.Quantum.PauliXZ
open scoped Matrix ComplexOrder

/-- The `0` bitstring on one qubit. -/
def x0 : Fin 1 → ZMod 2 := fun _ => 0

/-- The `1` bitstring on one qubit. -/
def x1 : Fin 1 → ZMod 2 := fun _ => 1

/-- The two one-qubit bitstrings differ. -/
theorem x0_ne_x1 : x0 ≠ x1 := by decide

/-- The `|0⟩⟨0|` density operator on one qubit. -/
def rho0 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.diagonal (Pi.single x0 1)

/-- The `|1⟩⟨1|` density operator on one qubit. -/
def sig1 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.diagonal (Pi.single x1 1)

/-- `|0⟩⟨0|` is positive semidefinite. -/
theorem rho0_pos : rho0.PosSemidef := by
  simp only [rho0]
  apply Matrix.PosSemidef.diagonal
  intro x
  rw [Pi.single_apply]
  by_cases hx : x = x0 <;> simp [hx]

/-- `|0⟩⟨0|` has trace one. -/
theorem rho0_trace : rho0.trace = 1 := by
  simp only [rho0, Matrix.trace_diagonal]
  exact Fintype.sum_pi_single' x0 (1 : ℂ)

/-- `|1⟩⟨1|` is positive semidefinite. -/
theorem sig1_pos : sig1.PosSemidef := by
  simp only [sig1]
  apply Matrix.PosSemidef.diagonal
  intro x
  rw [Pi.single_apply]
  by_cases hx : x = x1 <;> simp [hx]

/-- `|1⟩⟨1|` has trace one. -/
theorem sig1_trace : sig1.trace = 1 := by
  simp only [sig1, Matrix.trace_diagonal]
  exact Fintype.sum_pi_single' x1 (1 : ℂ)

/-- The two test states differ. -/
theorem rho_ne_sig : rho0 ≠ sig1 := by
  intro h
  have h0 : rho0 x0 x0 = 1 := by simp [rho0, Matrix.diagonal_apply_eq]
  have h1 : sig1 x0 x0 = 0 := by simp [sig1, Matrix.diagonal_apply_eq, x0_ne_x1]
  rw [h] at h0
  rw [h1] at h0
  exact zero_ne_one h0

/-- Nontrivial single-qubit key for the decryption test. -/
def a1 : Fin 1 → ZMod 2 := fun _ => 1

/-- Decryption at the nontrivial key recovers `|0⟩⟨0|`. -/
theorem decrypt_nontrivial :
    (pauliXZ a1 a1)ᴴ * (pauliXZ a1 a1 * rho0 * (pauliXZ a1 a1)ᴴ) * pauliXZ a1 a1
      = rho0 :=
  (quantumOneTimePad 1 rho0 rho0_pos rho0_trace).1 a1 a1

/-- The averaged ciphertext of `|0⟩⟨0|` is maximally mixed. -/
theorem avg_rho0 : averageCiphertext rho0 = ((2 : ℂ) ^ 1)⁻¹ • 1 :=
  (quantumOneTimePad 1 rho0 rho0_pos rho0_trace).2.1

/-- Both test states average to the same ciphertext. -/
theorem avg_indep : averageCiphertext rho0 = averageCiphertext sig1 :=
  (quantumOneTimePad 1 rho0 rho0_pos rho0_trace).2.2 sig1 sig1_pos sig1_trace

/-- Diagonal entry of the averaged ciphertext. -/
theorem avg_diag : averageCiphertext rho0 x0 x0 = 1 / 2 := by
  rw [avg_rho0, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_eq_left rfl,
    mul_one, pow_one, one_div]

/-- Off-diagonal entry of the averaged ciphertext vanishes. -/
theorem avg_offdiag : averageCiphertext rho0 x0 x1 = 0 := by
  rw [avg_rho0, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ite_eq_right x0_ne_x1, mul_zero]

end CSLibExtTest.ComputerScience.QuantumOneTimePad
