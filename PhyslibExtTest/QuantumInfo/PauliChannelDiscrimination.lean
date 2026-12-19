/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PauliChannelDiscrimination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open PauliDiscrimination Matrix Complex PauliMatrix
open scoped Matrix

namespace PauliDiscriminationExamples

private abbrev Q := Fin 2
private abbrev W := ProbDistribution (Fin 4)
private def idWeights : W := ProbDistribution.constant 0
private def flips : W := ProbDistribution.mk' ![0, 1/3, 1/3, 1/3]
  (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])

-- A Bell pair perfectly distinguishes the identity from a uniform random nonidentity flip;
-- without a reference, even the best qubit input and binary POVM succeed only 5/6 of the time.
example : (∃ E : POVM Bool (Q × Q),
      assistedSuccess idWeights flips (MState.pure (Ket.MES Q)) E = 1) ∧
    IsGreatest {s : ℝ | ∃ ρ : MState Q, ∃ E : POVM Bool Q,
      ((E.measure (channel idWeights ρ) true : ℝ) + (E.measure (channel flips ρ) false : ℝ))/2 = s}
      (5/6) := by
  have h₁ : 1/2 + (∑ i, |(idWeights i : ℝ) - flips i|)/4 = 1 := by
    norm_num [idWeights, flips, ProbDistribution.constant, Fin.sum_univ_four, ProbDistribution.mk']
  have h₂ : 1/2 + pairingValue idWeights flips / 4 = 5/6 := by
    norm_num [pairingValue, idWeights, flips, ProbDistribution.constant, ProbDistribution.mk']
  obtain ⟨E, hE⟩ := (assisted_maximum idWeights flips).2
  exact ⟨⟨E, hE.trans h₁⟩, h₂ ▸ (unassisted_maximum idWeights flips).1⟩

private def evenY : W := ProbDistribution.mk' ![1/2, 0, 1/2, 0]
  (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])

private def oddY : W := ProbDistribution.mk' ![0, 1/2, 0, 1/2]
  (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])

private def plusY : Ket Q :=
  ⟨![(1+I)/2, (-1+I)/2], by norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]⟩

private lemma action (p : W) (A : Matrix Q Q ℂ) : (channel p).map A =
    ∑ i, ((p i : ℝ) : ℂ) • ((![1, σ1, σ2, σ3] i) * A * (![1, σ1, σ2, σ3] i)ᴴ) := by
  change (∑ i, ((p i : ℝ) : ℂ) • MatrixMap.conj (![1, σ1, σ2, σ3] i)) A = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, MatrixMap.conj_apply]

-- Here only the Y pairing gives value 2. On the positive Y input, the two outputs have
-- opposite imaginary off-diagonal entries, and discrimination is perfect without a reference.
example : pairingValue evenY oddY = 2 ∧
    (channel evenY (MState.pure plusY)).m 0 1 = -I/2 ∧
    (channel oddY (MState.pure plusY)).m 0 1 = I/2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [pairingValue, evenY, oddY, ProbDistribution.mk']
  all_goals
    rw [CPTPMap.mat_coe_eq_apply_mat, action]
    norm_num [evenY, oddY, ProbDistribution.mk', Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.smul_apply, MState.pure_apply, plusY, Ket.apply, pauliMatrix,
      Matrix.one_apply, Complex.ext_iff, map_ofNat, smul_eq_mul]

-- Equal weight distributions give no advantage over a fair guess, for either type of input.
example (p : W) : (1/2 : ℝ) + (∑ i, |(p i : ℝ) - p i|)/4 = 1/2 ∧
    (1/2 : ℝ) + pairingValue p p/4 = 1/2 := by simp [pairingValue]

end PauliDiscriminationExamples
