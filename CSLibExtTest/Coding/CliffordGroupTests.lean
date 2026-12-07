/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CliffordGroup

open Matrix
open Cslib.CodingTheory Cslib.CodingTheory.Clifford

local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ
local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ

private def minusPhase : unitary ℂ := ⟨-1, by simp [Unitary.mem_iff]⟩

-- Independently conjugate every one-qubit Pauli by the matrix −I.
example (P : PauliGroup 1) :
    (-(1 : MQ 1)) * P.toMatrix * (-(1 : MQ 1))ᴴ = P.toMatrix := by
  simp

-- The single H gate preserves Paulis, by the existing conjugation rule.
example (P : PauliGroup 1) :
    hadamardAt 0 * P.toMatrix * (hadamardAt 0)ᴴ = (P.conjHadamard 0).toMatrix :=
  (P.toMatrix_conjHadamard 0).symm

example : (⟨hadamardAt 0, hadamardAt_mem_unitaryGroup 0⟩ : UQ 1) ∈ cliffordGroup 1 :=
  (mem_cliffordGroup_iff _).mpr fun P => ⟨_, (P.toMatrix_conjHadamard 0).symm⟩

example (P : PauliGroup 1) : pauliUnitaryHom 1 P ∈ cliffordGroup 1 :=
  pauli_mem_cliffordGroup P

example : (((scalarPhaseHom 1 minusPhase).val : UQ 1) : MQ 1) = -1 := by
  rw [coe_scalarPhaseHom]
  change (-1 : ℂ) • (1 : MQ 1) = -1
  simp

example (U : cliffordGroup 1) :
    (QuotientGroup.mk (scalarPhaseHom 1 minusPhase * U) : ProjectiveClifford 1) =
      QuotientGroup.mk U :=
  (projective_eq_iff _ _).mpr ⟨minusPhase, rfl⟩

example : evalCliffordCircuit ([] : List (CliffordGate 0)) = 1 := evalCliffordCircuit_nil 0

example : ((evalCliffordCircuit [.hadamard (0 : Fin 1)]).val : MQ 1) = hadamardAt 0 :=
  evalCliffordCircuit_hadamard 0

-- The phase 3/5 + (4/5)i has modulus one, but its square has imaginary part 24/25.
private noncomputable def z : ℂ := ⟨3 / 5, 4 / 5⟩

private noncomputable def nonPauliPhase : unitary ℂ := ⟨z, by
  simp only [Unitary.mem_iff, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  norm_num [z]⟩

example (P : PauliGroup 1) : ((scalarPhaseHom 1 nonPauliPhase).val : MQ 1) ≠ P.toMatrix := by
  intro h
  rw [coe_scalarPhaseHom] at h
  have hsq := P.toMatrix_mul_self
  rw [← h, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul] at hsq
  rcases hsq with he | he
  · have hi := congrArg (fun M : MQ 1 => (M 0 0).im) he
    norm_num [Matrix.smul_apply, Matrix.one_apply, Complex.mul_im, nonPauliPhase, z] at hi
  · have hi := congrArg (fun M : MQ 1 => (M 0 0).im) he
    norm_num [Matrix.smul_apply, Matrix.one_apply, Complex.mul_im, nonPauliPhase, z] at hi

example (U : cliffordGroup 1) :
    (QuotientGroup.mk (scalarPhaseHom 1 nonPauliPhase * U) : ProjectiveClifford 1) =
      QuotientGroup.mk U :=
  (projective_eq_iff _ _).mpr ⟨nonPauliPhase, rfl⟩

private def inputBits : Fin 2 → ZMod 2 := ![1, 0]
private def outputBits : Fin 2 → ZMod 2 := ![1, 1]
private theorem different : (0 : Fin 2) ≠ 1 := by decide

-- S on the target, then CNOT: |10⟩ gets phase 1 before the target flips.
example :
    ((evalCliffordCircuit ([.phase (1 : Fin 2)] ++ [.cnot 0 1 different])).val : MQ 2)
      outputBits inputBits = 1 := by
  rw [evalCliffordCircuit_append]
  change (∑ w, ((evalCliffordCircuit [.cnot 0 1 different]).val : MQ 2) outputBits w *
    ((evalCliffordCircuit [.phase (1 : Fin 2)]).val : MQ 2) w inputBits) = 1
  rw [Fintype.sum_eq_single inputBits]
  · rw [evalCliffordCircuit_cnot_apply, evalCliffordCircuit_phase_apply]
    have h : outputBits = Function.update inputBits 1 (inputBits 1 + inputBits 0) := by decide
    simp [h, inputBits]
  · intro w hw
    rw [evalCliffordCircuit_phase_apply, ite_eq_right hw, mul_zero]

-- In the other order, the same transition has phase i; this detects reversed composition.
example :
    ((evalCliffordCircuit ([.cnot 0 1 different] ++ [.phase (1 : Fin 2)])).val : MQ 2)
      outputBits inputBits = Complex.I := by
  rw [evalCliffordCircuit_append]
  change (∑ w, ((evalCliffordCircuit [.phase (1 : Fin 2)]).val : MQ 2) outputBits w *
    ((evalCliffordCircuit [.cnot 0 1 different]).val : MQ 2) w inputBits) = Complex.I
  rw [Fintype.sum_eq_single outputBits]
  · rw [evalCliffordCircuit_phase_apply, evalCliffordCircuit_cnot_apply]
    have h : outputBits = Function.update inputBits 1 (inputBits 1 + inputBits 0) := by decide
    have hv : (outputBits 1).val = 1 := by decide
    rw [ite_eq_left rfl, ite_eq_left h, hv, pow_one, mul_one]
  · intro w hw
    rw [evalCliffordCircuit_phase_apply, ite_eq_right (Ne.symm hw), zero_mul]
