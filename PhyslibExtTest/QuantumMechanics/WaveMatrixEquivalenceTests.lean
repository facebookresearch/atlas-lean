/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.WaveMatrixEquivalence

@[expose] public section

/-!
# Client tests for wave–matrix equivalence of quantum mechanics

Smoke tests applying the wave-to-matrix unitary isomorphism, Heisenberg–Born–Jordan
matrix identities, essential self-adjointness and unitary equivalence of the 1D harmonic
oscillator Hamiltonian, Heisenberg's matrix equations of motion, and axiom audits.
-/

set_option autoImplicit false

open InnerProductSpace QuantumMechanics QuantumMechanics.WaveMatrixEquivalence
open scoped lp

section Tests

example (Q : HarmonicOscillator 1) (φ ψ : Q.HS) :
    ⟪waveToMatrixEquiv Q φ, waveToMatrixEquiv Q ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  waveToMatrixEquiv_inner Q φ ψ

example (Q : HarmonicOscillator 1) (m n : ℕ) :
    (∑' k : ℕ, (positionMatrix Q m k * momentumMatrix Q k n -
        momentumMatrix Q m k * positionMatrix Q k n)) =
      if m = n then Complex.I * (Constants.ℏ : ℂ) else 0 :=
  matrix_canonical_commutation_relation Q m n

example (Q : HarmonicOscillator 1) :
    Q.hamiltonian.IsEssentiallySelfAdjoint :=
  hamiltonian_isEssentiallySelfAdjoint Q

example (Q : HarmonicOscillator 1) :
    LinearPMap.unitaryConj (waveToMatrixEquiv Q) Q.hamiltonian.closure =
      matrixDiagonalOp (fun n => Q.eigenEnergy (fun _ => n)) :=
  unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp Q

example (Q : HarmonicOscillator 1) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => positionMatrixHeisenberg Q s m n)
      (((Q.m : ℝ) : ℂ)⁻¹ * momentumMatrixHeisenberg Q t m n) t :=
  hasDerivAt_positionMatrixHeisenberg Q m n t

example (Q : HarmonicOscillator 1) {ψ : Q.HS} (hψ : ψ ∈ Q.hamiltonian.closure.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => waveTimeEvolution Q s ψ)
      ((-Complex.I / (Constants.ℏ : ℂ)) •
        Q.hamiltonian.closure
          ⟨waveTimeEvolution Q t ψ, waveTimeEvolution_mem_hamiltonian_closure_domain Q t hψ⟩) t :=
  hasDerivAt_waveTimeEvolution Q hψ t

example : loweringMatrix 0 1 = 1 := by
  simp [loweringMatrix]

example : raisingMatrix 1 0 = 1 := by
  simp [raisingMatrix]

example (Q : HarmonicOscillator 1) :
    positionMatrix Q 0 1 = ((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) := by
  simp [positionMatrix, loweringMatrix, raisingMatrix]

example (Q : HarmonicOscillator 1) :
    hamiltonianMatrix Q 0 0 = (Q.eigenEnergy (fun _ => 0) : ℂ) := by
  simp [hamiltonianMatrix]

end Tests

#print axioms oneDim_eigenfunction_completeness
#print axioms eigenstates_complete_oneDim
#print axioms waveToMatrixEquiv_inner
#print axioms inner_eigenstate_position
#print axioms inner_eigenstate_momentum
#print axioms inner_eigenstate_hamiltonian
#print axioms matrix_canonical_commutation_relation
#print axioms matrix_hamiltonian_eq_kinetic_add_potential
#print axioms matrixDiagonalOp_isSelfAdjoint
#print axioms hamiltonian_isEssentiallySelfAdjoint
#print axioms unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp
#print axioms hamiltonian_closure_eigenvalue_iff
#print axioms continuous_waveTimeEvolution
#print axioms waveTimeEvolution_eigenstate
#print axioms hasDerivAt_waveTimeEvolution
#print axioms positionMatrixHeisenberg_eq_wave_inner
#print axioms momentumMatrixHeisenberg_eq_wave_inner
#print axioms hasDerivAt_positionMatrixHeisenberg
#print axioms hasDerivAt_momentumMatrixHeisenberg
#print axioms matrix_canonical_commutation_relation_heisenberg
