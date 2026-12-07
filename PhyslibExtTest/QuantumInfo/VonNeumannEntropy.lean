/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.VonNeumannEntropy

/-!
# Tests for von Neumann entropy and Holevo information

Tests for spectral entropy, pure states, entropy bounds,
ensemble averages, and Holevo information.
-/

namespace PhyslibExtTest.QuantumInfo.VonNeumannEntropy

open PhyslibExt.QuantumInfo.VonNeumannEntropy

noncomputable section

/-- The entropy kernel vanishes at zero. -/
example : entropyKernel 0 = 0 := by
  simp [entropyKernel]

/-- Pure states have zero von Neumann entropy. -/
example (ψ : Ket (Fin 2)) :
    vonNeumannEntropy (MState.pure ψ) = 0 := by
  exact vonNeumannEntropy_pure_zero ψ

/-- Von Neumann entropy is nonnegative. -/
example (ρ : MState (Fin 2)) :
    0 ≤ vonNeumannEntropy ρ := by
  exact vonNeumannEntropy_nonneg ρ

/-- Von Neumann entropy equals the Shannon entropy of the spectrum. -/
example (ρ : MState (Fin 2)) :
    vonNeumannEntropy ρ = Hₛ ρ.spectrum := by
  exact vonNeumannEntropy_eq_spectrum ρ

/-- Entropy is bounded by the logarithm of the dimension. -/
example (ρ : MState (Fin 2)) :
    vonNeumannEntropy ρ ≤ Real.log 2 := by
  simpa using vonNeumannEntropy_le_log_card (d := Fin 2) ρ

/-- The maximally mixed qubit state attains the entropy bound. -/
example :
    vonNeumannEntropy (MState.uniform : MState (Fin 2)) =
      Real.log 2 := by
  simpa [vonNeumannEntropy] using
    (vonNeumannEntropy_uniform_eq_log_card (d := Fin 2))

/-- A two-state ensemble with uniform probabilities. -/
def pureTwoEnsemble : MEnsemble (Fin 2) (Fin 2) :=
  ⟨fun i => MState.pure (Ket.basis i), ProbDistribution.uniform⟩


/-- The uniform mixture of the two computational-basis states is maximally mixed. -/
private theorem pureTwoEnsemble_mix :
    Ensemble.mix pureTwoEnsemble =
      (MState.uniform : MState (Fin 2)) := by
  apply MState.ext_m
  classical
  ext i j
  rw [Ensemble.mix_of]
  fin_cases i <;> fin_cases j <;>
    simp [pureTwoEnsemble, MState.m, MState.pure, Ket.basis,
      MState.uniform, MState.ofClassical, HermitianMat.diagonal,
      ProbDistribution.uniform_def, Matrix.vecMulVec_apply,
      Ket.to_bra, Ket.coe_fun_eq, Bra.coe_fun_eq]

/-- The two orthogonal pure states have Holevo information log 2 nats. -/
theorem pureTwoEnsemble_holevo :
    holevoInformation pureTwoEnsemble = Real.log 2 := by
  rw [holevoInformation, pureTwoEnsemble_mix]
  have h_uniform :
      Sᵥₙ (MState.uniform : MState (Fin 2)) = Real.log 2 := by
    simpa [vonNeumannEntropy] using
      (vonNeumannEntropy_uniform_eq_log_card (d := Fin 2))
  rw [h_uniform]
  simp [pureTwoEnsemble, MEnsemble.states, Sᵥₙ_of_pure_zero]

/-- The same ensemble carries exactly one bit of Holevo information. -/
theorem pureTwoEnsemble_holevo_bits :
    holevoInformationBits pureTwoEnsemble = 1 := by
  rw [holevoInformationBits, pureTwoEnsemble_holevo]
  exact div_self (ne_of_gt (Real.log_pos (by norm_num)))

/-- A trivial ensemble has zero Holevo information. -/
example (ρ : MState (Fin 2)) :
    holevoInformation
      (Ensemble.trivial_mEnsemble ρ (0 : Fin 1)) = 0 := by
  exact holevoInformation_trivial_zero ρ 0

/-- The ensemble average is the probability-weighted matrix sum. -/
example (e : MEnsemble (Fin 2) (Fin 2)) :
    (Ensemble.mix e).m =
      ∑ i, (e.distr i : ℝ) • (e.states i).m := by
  exact ensembleAverage_matrix_sum e

/-- Zero-probability labels remain part of the ensemble. -/
example (ρ₀ ρ₁ : MState (Fin 2)) :
    let e : MEnsemble (Fin 2) (Fin 2) :=
      ⟨![ρ₀, ρ₁], ProbDistribution.constant 0⟩
    (e.distr 0 : ℝ) = 1 ∧
      (e.distr 1 : ℝ) = 0 ∧
      e.states 0 = ρ₀ ∧
      e.states 1 = ρ₁ := by
  simp [MEnsemble.states]

#print axioms entropyKernel_zero
#print axioms vonNeumannEntropy_nonneg
#print axioms vonNeumannEntropy_le_log_card
#print axioms vonNeumannEntropy_eq_spectrum
#print axioms vonNeumannEntropy_pure_zero
#print axioms vonNeumannEntropy_uniform_eq_log_card
#print axioms ensembleAverage_matrix_sum
#print axioms holevoInformation_trivial_zero

end

end PhyslibExtTest.QuantumInfo.VonNeumannEntropy
