/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Ensemble
public import QuantumInfo.States.Entanglement

/-!
# Von Neumann entropy and Holevo information

This module exposes the finite-dimensional von Neumann entropy and Holevo
information on ATLAS's bundled mixed-state and ensemble APIs.
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.VonNeumannEntropy

open scoped RealInnerProductSpace

noncomputable section

/-- The natural-log entropy kernel. The convention `0 * log 0 = 0` is
provided by Mathlib's real logarithm. -/
def entropyKernel (x : ℝ) : ℝ :=
  -x * Real.log x

/-- Von Neumann entropy of a mixed state. The entropy is in nats. -/
def vonNeumannEntropy {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : ℝ :=
  Sᵥₙ ρ

/-- Holevo information of a finite ensemble, in nats. -/
def holevoInformation {d X : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] [DecidableEq X] (e : MEnsemble d X) : ℝ :=
  Sᵥₙ (Ensemble.mix e) - ∑ x, (e.distr x : ℝ) * Sᵥₙ (e.states x)

/-- Holevo information in bits. -/
def holevoInformationBits {d X : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] [DecidableEq X] (e : MEnsemble d X) : ℝ :=
  holevoInformation e / Real.log 2

/-- The entropy kernel vanishes at zero. -/
@[simp] theorem entropyKernel_zero : entropyKernel 0 = 0 := by
  simp [entropyKernel]

/-- Von Neumann entropy is nonnegative. -/
theorem vonNeumannEntropy_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : 0 ≤ vonNeumannEntropy ρ := by
  exact Sᵥₙ_nonneg ρ

/-- Von Neumann entropy is the Shannon entropy of the state's eigenvalue distribution. -/
theorem vonNeumannEntropy_eq_spectrum {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : vonNeumannEntropy ρ = Hₛ ρ.spectrum := by
  rfl

/-- A pure state has zero von Neumann entropy. -/
@[simp] theorem vonNeumannEntropy_pure_zero {d : Type*} [Fintype d] [DecidableEq d]
    (ψ : Ket d) : vonNeumannEntropy (MState.pure ψ) = 0 := by
  simp [vonNeumannEntropy]

/-- Von Neumann entropy is bounded by the logarithm of the dimension. -/
theorem vonNeumannEntropy_le_log_card {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (ρ : MState d) :
    vonNeumannEntropy ρ ≤ Real.log (Fintype.card d) := by
  simpa [vonNeumannEntropy] using Sᵥₙ_le_log_d ρ

/-- The maximally mixed state attains the dimension upper bound. -/
theorem vonNeumannEntropy_uniform_eq_log_card {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] :
    vonNeumannEntropy (MState.uniform : MState d) = Real.log (Fintype.card d) := by
  simp [vonNeumannEntropy, MState.uniform, Sᵥₙ_ofClassical,
    Hₛ_uniform, Finset.card_univ]

/-- The ensemble average is the probability-weighted matrix sum. -/
theorem ensembleAverage_matrix_sum {d X : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] (e : MEnsemble d X) :
    (Ensemble.mix e).m = ∑ x, (e.distr x : ℝ) • (e.states x).m := by
  classical
  exact Ensemble.mix_of e

/-- Point-mass ensembles have zero Holevo information. -/
theorem holevoInformation_trivial_zero {d X : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] [DecidableEq X] (ρ : MState d) (x : X) :
    holevoInformation (Ensemble.trivial_mEnsemble ρ x) = 0 := by
  classical
  rw [holevoInformation, Ensemble.trivial_mEnsemble_mix]
  simp only [Ensemble.trivial_mEnsemble, MEnsemble.states,
    ProbDistribution.constant, DFunLike.coe, apply_ite,
    Prob.coe_one, Prob.coe_zero]
  simp [Finset.sum_ite_eq]

end

end PhyslibExt.QuantumInfo.VonNeumannEntropy
