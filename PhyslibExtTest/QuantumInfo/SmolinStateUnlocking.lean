/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.SmolinStateUnlocking
import Mathlib.Tactic.NormNum

noncomputable section

open SmolinUnlocking Matrix Complex
open scoped Matrix Kronecker PauliMatrix

namespace SmolinExamples

-- Exchanging B and C changes the pairing from AB:CD to AC:BD, not merely the order of
-- qubits within either pair. The regrouped density is still bipartite separable.
example : let π := Equiv.swap (1 : Fin 4) 2
    partyOrder π ((0, 0), (1, 1)) = ((0, 1), (0, 1)) ∧
      (fourPartyState.relabel (partyOrder π)).IsSeparable := by
  refine ⟨?_, (balanced_cuts _).2⟩; decide

-- The 0001/1110 block of the original density vanishes. A single-site partial transpose
-- gives it zero diagonal but coherence 1/8, which accounts for its negative eigenvalue.
example : let x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := ((0,0),(0,1))
    let y : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := ((1,1),(1,0))
    fourPartyState.m x y = 0 ∧ singleCutMatrix 2 x x = 0 ∧ singleCutMatrix 2 x y = 1/8 := by
  intro x y; rw [density_formula.2, (negative_single_cut 2).1]
  norm_num [x, y, PauliMatrix.pauliMatrix, Matrix.one_apply]

-- Joining A and C and reporting Φ⁻ leaves the remote coherence between 00 and 11 negative.
-- Its value would be only −1/8 before normalization. The recovered singlet is antisymmetric.
example : let S := bellBranch (Equiv.swap (1 : Fin 4) 2) 1
    S.trace.re = 1/4 ∧ S.traceLeft (0,0) (1,1) = -1/8 ∧
    (S.trace.re)⁻¹ • S.traceLeft (0,0) (1,1) = -1/2 ∧
    (MState.pure (bellKet 3)).m (0,1) (1,0) = -1/2 := by
  intro S
  obtain ⟨hp, _, hc, _, _⟩ := unlock_pair (Equiv.swap (1 : Fin 4) 2) 1
  change S.trace.re = 1/4 at hp
  have e := congrFun₂ hc (0,0) (1,1)
  change S.trace.re⁻¹ • S.traceLeft (0,0) (1,1) = _ at e
  have hroot : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hm : (MState.pure (bellKet 1)).m (0,0) (1,1) = -1/2 := by
    norm_num [MState.pure_apply, Ket.apply, bellKet, ← mul_inv, hroot]
  rw [hm] at e
  refine ⟨hp, ?_, e, ?_⟩
  · rw [hp] at e; norm_num [Complex.real_smul] at e; linear_combination e / 4
  · norm_num [MState.pure_apply, Ket.apply, bellKet, ← mul_inv, hroot]

end SmolinExamples
