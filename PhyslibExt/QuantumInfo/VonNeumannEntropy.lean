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
# Holevo information

This module exposes the Holevo information of finite-dimensional
mixed-state ensembles on ATLAS's bundled quantum-information APIs.
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.VonNeumannEntropy

open scoped RealInnerProductSpace

noncomputable section

/-- Holevo information of a finite ensemble `e`, in nats:
`Sᵥₙ (Ensemble.mix e) - ∑ x, (e.distr x : ℝ) * Sᵥₙ (e.states x)`,
where `Sᵥₙ` uses natural logarithms. -/
def holevoInformation {d X : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] [DecidableEq X] (e : MEnsemble d X) : ℝ :=
  Sᵥₙ (Ensemble.mix e) - ∑ x, (e.distr x : ℝ) * Sᵥₙ (e.states x)

/-- Holevo information of a finite ensemble in bits, obtained by
dividing its value in nats by `Real.log 2`. -/
def holevoInformationBits {d X : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] [DecidableEq X] (e : MEnsemble d X) : ℝ :=
  holevoInformation e / Real.log 2

/-- The trivial ensemble consisting entirely of copies of `ρ`, with all
probability concentrated at `x`, has zero Holevo information. -/
theorem holevoInformation_trivial_zero
    {d X : Type*} [Fintype d] [DecidableEq d]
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
