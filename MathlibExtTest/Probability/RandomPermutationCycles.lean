/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.RandomPermutationCycles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for cycle endings and the cycle count -/

open Equiv MetaMathlibExt ProbabilityTheory ProbabilityTheory.RandomPermutation
open MeasureTheory

-- The cycle (0 2 3) must be followed past 2 before starting the fixed point 1.
-- The ends are in chronological positions 3 and 4 (reversed indices 1 and 0).
example (i : Fin 4) : cycleEnd i (swap (0 : Fin 4) 3 * swap 0 2) = (if i < 2 then 1 else 0) := by
  fin_cases i <;> rfl

-- Fixed points count, but the empty permutation has no cycles to close.
example (σ : Perm (Fin 0)) : (cycleQuotientCount σ : ℝ) = 0 := by
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using cycleCount_eq_sum σ

local instance (n : ℕ) : MeasurableSpace (Perm (Fin n)) := ⊤

-- On two labels the two possible cycle counts are 1 and 2, so the variance is 1/4.
example : Var[fun σ : Perm (Fin 2) ↦ (cycleQuotientCount σ : ℝ); uniformOn Set.univ] = 1 / 4 := by
  rw [(variance_cycleCount 2).1, Fin.sum_univ_two]
  norm_num
