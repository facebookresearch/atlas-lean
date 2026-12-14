/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PrivateQuantumChannelDefs

@[expose] public section

namespace Cslib.Crypto.PrivateQuantumChannelTests

open Cslib.Crypto.PrivateQuantumChannel
open scoped ComplexOrder Matrix

/-- A key that is always the same carries no entropy. -/
theorem keyEntropy_point_mass : keyEntropy (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0) = 0 := by
  simp [keyEntropy]

/-- A uniform key on four values carries two bits. -/
theorem keyEntropy_uniform_four : keyEntropy (fun _ : Fin 4 => (1 / 4 : ℝ)) = 2 := by
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h : Real.logb 2 ((1 : ℝ) / 4) = -2 := by
    rw [one_div, Real.logb_inv, h4]
  simp only [keyEntropy, Fin.sum_univ_four, h]
  norm_num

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
      (fun _ : Fin 1 => 1) (fun _ => 1) 1 1 := by
  refine ⟨fun _ => zero_le_one, by simp, ⟨Matrix.PosSemidef.one, by simp⟩, ?_⟩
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
