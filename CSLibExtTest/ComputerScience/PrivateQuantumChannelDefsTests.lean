/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PrivateQuantumChannelDefs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Cslib.Crypto.PrivateQuantumChannelTests

open Cslib.Crypto.PrivateQuantumChannel
open scoped ComplexOrder Matrix

/-- A classical basis state is a pure state. -/
theorem isPureState_basisState {n : ℕ} (x : Qubits n) : IsPureState (basisState x) := by
  simp [IsPureState, basisState]

/-- The entries of `|φ⟩⟨φ|` are `φ x * conj (φ y)`. -/
theorem pureDensity_apply {n : ℕ} (φ : Qubits n → ℂ) (x y : Qubits n) :
    pureDensity φ x y = φ x * star (φ y) := rfl

/-- With no message qubit and no ancilla qubit the only pure state is the scalar of modulus `1`;
the single key, the identity unitary and the ancilla `1` hide it, with `ρ0 = 1`. -/
theorem isPrivateQuantumChannel_zero_qubits :
    IsPrivateQuantumChannel (n := 0) (a := 0) {φ | IsPureState φ}
      (fun _ : Fin 1 => 1) (PMF.pure 0) 1 1 := by
  refine ⟨⟨Matrix.PosSemidef.one, by simp⟩, ?_⟩
  intro φ hφ
  ext ⟨x, a⟩ ⟨y, b⟩
  have hx : x = y := Subsingleton.elim _ _
  have ha : a = b := Subsingleton.elim _ _
  subst hx ha
  have h1 : star φ ⬝ᵥ φ = 1 := hφ
  have h2 : ∑ z : Qubits 0, star (φ z) * φ z = 1 := h1
  have h3 : φ x * (starRingEnd ℂ) (φ x) = 1 := by
    rw [Finset.sum_eq_single x (fun b _ hb => absurd (Subsingleton.elim b x) hb)
      (fun h => absurd (Finset.mem_univ x) h), mul_comm] at h2
    simpa using h2
  simp [Matrix.kroneckerMap_apply, pureDensity, Matrix.vecMulVec_apply, h3]

end Cslib.Crypto.PrivateQuantumChannelTests
