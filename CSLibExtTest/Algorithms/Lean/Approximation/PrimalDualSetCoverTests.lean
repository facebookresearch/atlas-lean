/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for primal–dual weighted set cover

A free singleton is selected even though its slack is zero. The second iteration then
changes only the dual weight of the remaining uncovered element.
-/

namespace Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

private noncomputable def sample : Problem (Fin 2) (Fin 2) where
  family j := if j = 0 then {0} else {0, 1}
  weight j := if j = 0 then 0 else 2

private def s₀ : State (Fin 2) (Fin 2) := State.initial
private noncomputable def s₁ := sample.advance s₀ 0 0
private noncomputable def s₂ := sample.advance s₁ 1 1

private theorem chooseFree : sample.Admissible s₀ 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Problem.Covered, s₀, State.initial]
  · simp [sample]
  · intro l _
    fin_cases l <;> norm_num [Problem.slack, sample, s₀, State.initial]

example : ¬sample.Admissible s₀ 0 1 := by
  intro h
  have hle := h.2.2 0 (by simp [sample])
  norm_num [Problem.slack, sample, s₀, State.initial] at hle

example : sample.Run 1 s₁ := .step .initial ⟨0, 0, chooseFree, rfl⟩

example : s₁.chosen = {0} ∧ s₁.dual 0 = 0 := by
  norm_num [s₁, Problem.advance, Problem.slack, sample, s₀, State.initial]

private theorem chooseSecond : sample.Admissible s₁ 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Problem.Covered, sample, s₁, Problem.advance, s₀, State.initial]
  · simp [sample]
  · intro l hl
    fin_cases l
    · norm_num [sample] at hl
    · exact le_rfl

example : sample.Run 2 s₂ := .step (.step .initial ⟨0, 0, chooseFree, rfl⟩)
  ⟨1, 1, chooseSecond, rfl⟩

example : s₂.dual 0 = 0 ∧ s₂.dual 1 = 2 := by
  norm_num [s₂, s₁, Problem.advance, Problem.slack, sample, s₀, State.initial,
    Finset.sum_insert]

end Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
