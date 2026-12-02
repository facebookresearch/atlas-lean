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
