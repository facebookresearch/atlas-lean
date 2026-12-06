/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1026UpperBoundOneHolds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the upper bound in Erdős Problem 1026

Two is not admissible. A positive injective sequence of two decreasing increasing blocks
has both increasing and decreasing selections with two terms.

Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/

open MathlibExt.Combinatorics.ErdosProblem1026Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem1026UpperBoundOneHolds

example : (2 : ℝ) ∉ admissibleConstants := by
  intro h
  have hle : (2 : ℝ) ≤ 1 := upperBoundOne_holds h
  norm_num at hle

private noncomputable def twoBlocks : Fin 4 → ℝ := ![13 / 10, 14 / 10, 11 / 10, 12 / 10]

example : Function.Injective twoBlocks ∧ ∀ i, 0 < twoBlocks i := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [twoBlocks] at *
  · intro i
    fin_cases i <;> norm_num [twoBlocks]

example : (27 / 10 : ℝ) ∈ monotonicSubsequenceSums twoBlocks := by
  refine ⟨{0, 1}, Or.inl ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      norm_num [twoBlocks] at *
  · norm_num [twoBlocks]

example : (12 / 5 : ℝ) ∈ monotonicSubsequenceSums twoBlocks := by
  refine ⟨{0, 2}, Or.inr ?_, ?_⟩
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      norm_num [twoBlocks] at *
  · norm_num [twoBlocks]

end MathlibExtTest.Combinatorics.ErdosProblem1026UpperBoundOneHolds
