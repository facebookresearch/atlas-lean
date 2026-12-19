/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.VonNeumannEntropy

/-!
# Tests for Holevo information

Tests for finite ensembles, including orthogonal pure states,
trivial ensembles, and zero-probability labels.
-/

namespace PhyslibExtTest.QuantumInfo.VonNeumannEntropy

open PhyslibExt.QuantumInfo.VonNeumannEntropy

noncomputable section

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
    simp [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ]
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

/-- Zero-probability labels remain part of the ensemble. -/
example (ρ₀ ρ₁ : MState (Fin 2)) :
    let e : MEnsemble (Fin 2) (Fin 2) :=
      ⟨![ρ₀, ρ₁], ProbDistribution.constant 0⟩
    (e.distr 0 : ℝ) = 1 ∧
      (e.distr 1 : ℝ) = 0 ∧
      e.states 0 = ρ₀ ∧
      e.states 1 = ρ₁ := by
  simp [MEnsemble.states]

#print axioms holevoInformation_trivial_zero
#print axioms pureTwoEnsemble_holevo
#print axioms pureTwoEnsemble_holevo_bits
