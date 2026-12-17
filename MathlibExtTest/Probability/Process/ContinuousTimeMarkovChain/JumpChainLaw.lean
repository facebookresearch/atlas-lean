/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the law of the jump chain

On the two-state rate matrix `!![-1, 1; 2, -2]` every jump goes to the other state, so the jump
chain from `0` alternates `0, 1, 0, …` almost surely; on the zero generator every state is
absorbing and the jump chain stays put. The law of a function of the first states, read off
`ctmcJumpPath`.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw

private def q2 : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 2, -2]

private theorem isRateMatrix_q2 : IsRateMatrix q2 where
  nonneg_of_ne i j h := by fin_cases i <;> fin_cases j <;> simp_all [q2]
  sum_row i := by fin_cases i <;> simp [q2, Fin.sum_univ_two]

private theorem isRateMatrix_zero : IsRateMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) where
  nonneg_of_ne _ _ _ := le_rfl
  sum_row _ := by simp

/-- With no jump, the path is the starting state. -/
example (i : Fin 2) : ctmcJumpPath isRateMatrix_q2 0 i = PMF.pure [i] := rfl

/-- The first two jumps of the alternating chain: `0, 1, 0` almost surely. -/
example : ctmcInputMeasure isRateMatrix_q2 {ω | ctmcJumpPrefix 0 ω 2 = [0, 1, 0]} = 1 := by
  rw [ctmcInputMeasure_ctmcJumpPrefix_eq]
  simp [ctmcJumpPath, IsRateMatrix.ctmcJumpPMF, ctmcJumpMatrix, q2, PMF.bind_apply,
    PMF.map_apply, tsum_fintype, Fin.sum_univ_two]

/-- The law of a function of the first states, here the number of states listed. -/
example : (ctmcInputMeasure isRateMatrix_q2).map (fun ω ↦ (ctmcJumpPrefix 0 ω 3).length) =
    ((ctmcJumpPath isRateMatrix_q2 3 0).map List.length).toMeasure :=
  map_ctmcInputMeasure_comp_ctmcJumpPrefix isRateMatrix_q2 3 0 List.length

/-- The zero generator: the jump chain never moves, so `Y 1 = 0` from `0` almost surely. -/
example : ctmcInputMeasure isRateMatrix_zero {ω | ctmcJumpPrefix 0 ω 1 = [0, 0]} = 1 := by
  rw [ctmcInputMeasure_ctmcJumpPrefix_eq]
  simp [ctmcJumpPath, IsRateMatrix.ctmcJumpPMF, ctmcJumpMatrix, PMF.bind_apply,
    PMF.map_apply, tsum_fintype]

/-- The alternating chain never stays put, so the list `[0, 0, 1]`, whose first step stays at `0`,
gets no mass from the law of the first two jumps. -/
example : ctmcJumpPath isRateMatrix_q2 2 0 [0, 0, 1] = 0 := by
  by_contra h
  have := (chain'_of_ctmcJumpPath_ne_zero isRateMatrix_q2 h).2.2
  simp [ctmcJumpMatrix, q2] at this

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw
