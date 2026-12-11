/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps

/-!
# Tests for Markov jump counts and Markov rewards

The zero matrix on two states is a rate matrix whose chain never jumps: $P(s) = e^{0} = 1$ for
every $s$. The expected number of jumps from `0` to `1` up to time $t$, jointly with any end state,
is then $0$. Started at `0`, the chain stays at `0`: the expected time in `0` up to time $t$,
jointly with $X_t = 0$, is $t$, and so is the expected time in `0` given $X_t = 0$. For every rate
matrix, no jump is expected by time $0$.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps

private theorem isRateMatrix_zero : IsRateMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩

private theorem ctmcTransition_zero_matrix (s : ℝ) :
    ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) s = 1 := by
  simp [ctmcTransition]

-- The chain of the zero matrix makes no jump from `0` to `1` in expectation.
example (i j : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ctmcJumpCount 0 i 0 1 t ω * {ω | ctmcPath 0 i ω t = j}.indicator 1 ω
        ∂ctmcInputMeasure isRateMatrix_zero = 0 := by
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime i j t).1 0 1
    (by decide)).1]
  simp

-- Started at `0`, the chain of the zero matrix spends all of `[0, t]` in `0`.
example (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime 0 0 0 t ω * {ω | ctmcPath 0 0 ω t = 0}.indicator 1 ω
        ∂ctmcInputMeasure isRateMatrix_zero = t := by
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime 0 0 t).2 0).1]
  simp [ctmcTransition_zero_matrix]

-- The same, given the end state `X_t = 0`, which has probability `1`.
example (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime 0 0 0 t ω
        ∂(ctmcInputMeasure isRateMatrix_zero)[|{ω | ctmcPath 0 0 ω t = 0}] = t := by
  have hP : 0 < ctmcTransition (0 : Matrix (Fin 2) (Fin 2) ℝ) t 0 0 := by
    simp [ctmcTransition_zero_matrix]
  rw [((isRateMatrix_zero.expectation_ctmcJumpCount_ctmcOccupationTime 0 0 t).2 0).2 hP]
  simp [ctmcTransition_zero_matrix]

-- For every rate matrix, no jump is expected by time `0`.
example {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b) (i j : ι) :
    ∫⁻ ω, ctmcJumpCount Q i a b 0 ω * {ω | ctmcPath Q i ω 0 = j}.indicator 1 ω
        ∂ctmcInputMeasure hQ = 0 := by
  rw [((hQ.expectation_ctmcJumpCount_ctmcOccupationTime i j 0).1 a b hab).1]
  simp

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.MarkovJumps
