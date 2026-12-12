/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.SwitchingAbsorption
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the slow-switching limit -/

open Filter Matrix Topology

namespace SwitchingAbsorptionTest

-- From state 1 the first phase selects 0 or 2 equally; the second freezes the state.
private noncomputable def first : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 1/2,0,1/2; 0,0,1]

private theorem stochastic : first ∈ rowStochastic ℝ (Fin 3) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [first]
  · fin_cases i <;> norm_num [first, Fin.sum_univ_three]

example : Tendsto (fun n : ℕ => limUnder atTop fun k : ℕ =>
    ((first ^ n * (1 : Matrix (Fin 3) (Fin 3) ℝ) ^ n) ^ k) 1 2) atTop
      (𝓝 (limUnder atTop fun k : ℕ => (first ^ k) 1 2)) := by
  apply tendsto_absorption_of_long_first_block stochastic (one_mem _) (e := 0) (by decide)
    (by norm_num [first]) (by norm_num [first]) (by simp) (by simp)
  intro x hx hy
  fin_cases x <;> first | contradiction | exact ⟨1, Or.inr (by norm_num [first])⟩

end SwitchingAbsorptionTest
