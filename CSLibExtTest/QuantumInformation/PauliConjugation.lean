/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.QuantumInformation.PauliConjugation

@[expose] public section

/-!
# Tests for unitaries determined up to phase by Pauli conjugation

On one qubit, the scalar unitary `-1 • 1` agrees with the identity on every Pauli
conjugation, lies in the Clifford group, and is recovered as a global phase by each
clause; conversely, the phase `exp (I * π) = -1` is shown to fix every Pauli group
element by conjugation. On two qubits, the Hadamard circuit and its `Complex.I` phase
shift agree on every Pauli conjugation and on the single-qubit generators, and both
clauses recover them as differing by a global phase.
-/

namespace CSLibExtTest.QuantumInformation.PauliConjugation

open scoped Matrix
open Cslib.CodingTheory
open Cslib.CodingTheory.CSS Cslib.CodingTheory.Clifford
open MathlibExt.QuantumInformation.PauliConjugationWanted

local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ

/-- The scalar unitary `-1 • 1` on one qubit. -/
private noncomputable def negPhaseUnitary : UQ 1 := ⟨(-1 : ℂ) • (1 : MQ 1), by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_neg, star_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_one, smul_smul, neg_mul_neg, one_mul, one_smul]⟩

/-- The matrix of `negPhaseUnitary` is `-1 • 1`. -/
private theorem coe_negPhaseUnitary : (negPhaseUnitary : MQ 1) = (-1 : ℂ) • (1 : MQ 1) :=
  rfl

/-- Conjugation by `-1 • 1` fixes every one-qubit matrix. -/
private theorem scalar_conj_neg (M : MQ 1) :
    ((-1 : ℂ) • (1 : MQ 1)) * M * (((-1 : ℂ) • (1 : MQ 1)))ᴴ = M := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hs : star (-1 : ℂ) = -1 := by simp [star_neg, star_one]
  rw [hs]
  have e : ((-1 : ℂ) • (1 : MQ 1)) * M * ((-1 : ℂ) • (1 : MQ 1))
      = ((-1 : ℂ) * (-1 : ℂ)) • M := by
    rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, smul_smul]
  rw [e, neg_mul_neg, one_mul, one_smul]

example : ∃ θ : ℝ, (negPhaseUnitary : MQ 1)
    = Complex.exp (Complex.I * (θ : ℂ)) • ((1 : UQ 1) : MQ 1) := by
  have hPauli : ∀ a b : Fin 1 → ZMod 2,
      (negPhaseUnitary : MQ 1) * pauli a b * (negPhaseUnitary : MQ 1)ᴴ =
        ((1 : UQ 1) : MQ 1) * pauli a b * (((1 : UQ 1) : MQ 1))ᴴ := by
    intro a b
    rw [coe_negPhaseUnitary, Submonoid.coe_one, Matrix.conjTranspose_one, scalar_conj_neg,
      one_mul, mul_one]
  exact (unitary_determined_up_to_phase 1).1 _ _ hPauli

example : ∃ θ : ℝ, (negPhaseUnitary : MQ 1)
    = Complex.exp (Complex.I * (θ : ℂ)) • ((1 : UQ 1) : MQ 1) := by
  have hWmem : negPhaseUnitary ∈ cliffordGroup 1 := by
    rw [mem_cliffordGroup_iff]
    intro P
    exact ⟨P, by rw [coe_negPhaseUnitary]; exact scalar_conj_neg P.toMatrix⟩
  have h1mem : (1 : UQ 1) ∈ cliffordGroup 1 := Subgroup.one_mem _
  have hGen : ∀ j : Fin 1,
      (negPhaseUnitary : MQ 1) * pauli (Pi.single j 1) 0 * (negPhaseUnitary : MQ 1)ᴴ =
        ((1 : UQ 1) : MQ 1) * pauli (Pi.single j 1) 0 * (((1 : UQ 1) : MQ 1))ᴴ ∧
      (negPhaseUnitary : MQ 1) * pauli 0 (Pi.single j 1) * (negPhaseUnitary : MQ 1)ᴴ =
        ((1 : UQ 1) : MQ 1) * pauli 0 (Pi.single j 1) * (((1 : UQ 1) : MQ 1))ᴴ := by
    intro j
    constructor
    · rw [coe_negPhaseUnitary, Submonoid.coe_one, Matrix.conjTranspose_one, scalar_conj_neg,
        one_mul, mul_one]
    · rw [coe_negPhaseUnitary, Submonoid.coe_one, Matrix.conjTranspose_one, scalar_conj_neg,
        one_mul, mul_one]
  exact (unitary_determined_up_to_phase 1).2.1 _ _ hWmem h1mem hGen

example : ∃ θ : ℝ, (negPhaseUnitary : MQ 1)
    = Complex.exp (Complex.I * (θ : ℂ)) • (1 : MQ 1) := by
  have hfix : ∀ P : PauliGroup 1,
      (negPhaseUnitary : MQ 1) * P.toMatrix * (negPhaseUnitary : MQ 1)ᴴ = P.toMatrix := by
    intro P
    rw [coe_negPhaseUnitary]
    exact scalar_conj_neg P.toMatrix
  exact ((unitary_determined_up_to_phase 1).2.2 _).mp hfix

example : ∀ P : PauliGroup 1,
    (negPhaseUnitary : MQ 1) * P.toMatrix * (negPhaseUnitary : MQ 1)ᴴ = P.toMatrix := by
  have hexp : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hW : (negPhaseUnitary : MQ 1)
      = Complex.exp (Complex.I * (Real.pi : ℂ)) • (1 : MQ 1) := by
    rw [coe_negPhaseUnitary, ← hexp]
  have hiff := (unitary_determined_up_to_phase 1).2.2 negPhaseUnitary
  exact hiff.mpr ⟨Real.pi, hW⟩

/-- The Hadamard circuit on qubit `0` of two qubits, as a unitary. -/
private noncomputable def hadamardV : UQ 2 :=
  (evalCliffordCircuit [CliffordGate.hadamard (0 : Fin 2)]).val

/-- The Hadamard circuit is Clifford. -/
private theorem hadamardV_mem : hadamardV ∈ cliffordGroup 2 :=
  (evalCliffordCircuit [CliffordGate.hadamard (0 : Fin 2)]).property

/-- `Complex.I` is a unit phase: `I * star I = 1`. -/
private theorem I_mul_star_I : Complex.I * star Complex.I = 1 := by
  rw [RCLike.star_def, RCLike.mul_conj, Complex.norm_I]
  norm_num

/-- The `Complex.I` phase shift of the Hadamard circuit, as a unitary. -/
private noncomputable def phaseShiftUnitary : UQ 2 :=
  ⟨Complex.I • (hadamardV : MQ 2), by
    have hV : (hadamardV : MQ 2) * (hadamardV : MQ 2)ᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hadamardV.property
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      hV, smul_smul, I_mul_star_I, one_smul]⟩

/-- The matrix of `phaseShiftUnitary` is `Complex.I •` the Hadamard matrix. -/
private theorem coe_phaseShiftUnitary :
    (phaseShiftUnitary : MQ 2) = Complex.I • (hadamardV : MQ 2) :=
  rfl

/-- Conjugation by the phase-shifted Hadamard agrees with conjugation by the
Hadamard circuit on every two-qubit matrix: the phases cancel. -/
private theorem phaseShift_conj (M : MQ 2) :
    (Complex.I • (hadamardV : MQ 2)) * M * ((Complex.I • (hadamardV : MQ 2)))ᴴ
      = (hadamardV : MQ 2) * M * (hadamardV : MQ 2)ᴴ := by
  rw [Matrix.conjTranspose_smul]
  have e : (Complex.I • (hadamardV : MQ 2)) * M * (star Complex.I • (hadamardV : MQ 2)ᴴ)
      = (Complex.I * star Complex.I) • ((hadamardV : MQ 2) * M * (hadamardV : MQ 2)ᴴ) := by
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [e, I_mul_star_I, one_smul]

/-- The phase-shifted Hadamard circuit is Clifford, since it conjugates each Pauli
matrix exactly as the Hadamard circuit does. -/
private theorem phaseShift_mem_clifford : phaseShiftUnitary ∈ cliffordGroup 2 := by
  rw [mem_cliffordGroup_iff]
  intro P
  obtain ⟨Q, hQ⟩ := (mem_cliffordGroup_iff hadamardV).mp hadamardV_mem P
  refine ⟨Q, ?_⟩
  rw [coe_phaseShiftUnitary, phaseShift_conj]
  exact hQ

example : ∃ θ : ℝ, (phaseShiftUnitary : MQ 2)
    = Complex.exp (Complex.I * (θ : ℂ)) • (hadamardV : MQ 2) := by
  have hPauli : ∀ a b : Fin 2 → ZMod 2,
      (phaseShiftUnitary : MQ 2) * pauli a b * (phaseShiftUnitary : MQ 2)ᴴ =
        (hadamardV : MQ 2) * pauli a b * (hadamardV : MQ 2)ᴴ := by
    intro a b
    rw [coe_phaseShiftUnitary, phaseShift_conj]
  exact (unitary_determined_up_to_phase 2).1 _ _ hPauli

example : ∃ θ : ℝ, (phaseShiftUnitary : MQ 2)
    = Complex.exp (Complex.I * (θ : ℂ)) • (hadamardV : MQ 2) := by
  have hGen : ∀ j : Fin 2,
      (phaseShiftUnitary : MQ 2) * pauli (Pi.single j 1) 0 * (phaseShiftUnitary : MQ 2)ᴴ =
        (hadamardV : MQ 2) * pauli (Pi.single j 1) 0 * (hadamardV : MQ 2)ᴴ ∧
      (phaseShiftUnitary : MQ 2) * pauli 0 (Pi.single j 1) * (phaseShiftUnitary : MQ 2)ᴴ =
        (hadamardV : MQ 2) * pauli 0 (Pi.single j 1) * (hadamardV : MQ 2)ᴴ := by
    intro j
    constructor
    · rw [coe_phaseShiftUnitary, phaseShift_conj]
    · rw [coe_phaseShiftUnitary, phaseShift_conj]
  exact (unitary_determined_up_to_phase 2).2.1 _ _ phaseShift_mem_clifford hadamardV_mem hGen

end CSLibExtTest.QuantumInformation.PauliConjugation
