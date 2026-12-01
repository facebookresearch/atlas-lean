/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for primal–dual weighted set cover

A free singleton is selected even though its slack is zero. The second iteration then
changes only the dual weight of the remaining uncovered element. The same instance
checks the terminal dual, maximum frequency, and both cover objective values.
-/

namespace Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

private noncomputable def sample : Problem (Fin 2) (Fin 2) where
  family j := if j = 0 then {0} else {0, 1}
  weight j := if j = 0 then 0 else 2

private def s₀ : State (Fin 2) (Fin 2) := State.initial
private noncomputable def s₁ := sample.advance s₀ 0 0
private noncomputable def s₂ := sample.advance s₁ 1 1

-- The initial slack really is zero, rather than a later update canceling an initial dual.
example : sample.slack s₀.dual 0 = 0 := by
  norm_num [Problem.slack, sample, s₀, State.initial]

-- Unrestricted states need not have nonnegative slack.
example : (sample.advance ⟨∅, fun _ => 1⟩ 0 0).dual 0 = 0 := by
  norm_num [Problem.advance, Problem.slack, sample]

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

example : sample.frequency = 2 := by decide

-- The maximum incidence is at element 2; it is not the largest size of a set.
private noncomputable def unequalIncidence : Problem (Fin 4) (Fin 4) where
  family j := if j = 0 then Finset.univ else if j = 3 then {0} else {2}
  weight _ := 1

example : unequalIncidence.frequency = 3 := by decide

private theorem terminalDualZero : s₂.dual 0 = 0 := by
  norm_num [s₂, s₁, Problem.advance, Problem.slack, sample, s₀, State.initial,
    Finset.sum_insert]

private theorem terminalDualOne : s₂.dual 1 = 2 := by
  norm_num [s₂, s₁, Problem.advance, Problem.slack, sample, s₀, State.initial,
    Finset.sum_insert]

-- The starting dual is feasible even though the paid set is not yet tight.
example : sample.DualFeasible s₀.dual := by
  constructor
  · intro i
    simp [s₀, State.initial]
  · intro j
    fin_cases j <;> norm_num [Problem.slack, sample, s₀, State.initial]

example : ¬sample.DualFeasible (fun i => if i = 0 then 0 else 3) := by
  intro h
  have slackNonneg := h.2 1
  norm_num [Problem.slack, sample, Finset.sum_insert] at slackNonneg

example : ¬sample.DualFeasible (fun i => if i = 0 then 0 else -1) := by
  intro h
  have weightNonneg := h.1 1
  norm_num at weightNonneg

example : sample.DualFeasible s₂.dual := by
  constructor
  · intro i
    fin_cases i <;> norm_num [terminalDualZero, terminalDualOne]
  · intro j
    fin_cases j <;> norm_num [Problem.slack, sample, Finset.sum_insert,
      terminalDualZero, terminalDualOne]

example : Problem.dualValue s₂.dual = 2 := by
  norm_num [Problem.dualValue, Fin.sum_univ_two, terminalDualZero, terminalDualOne]

private noncomputable def fractional : Fin 2 → ℝ := fun j => if j = 0 then 0 else 1

example : ¬sample.FractionalCover (fun j => if j = 0 then -1 else 2) := by
  intro h
  have coeffNonneg := h.1 0
  norm_num at coeffNonneg

private theorem containingZero : (Finset.univ.filter fun j : Fin 2 =>
    (0 : Fin 2) ∈ sample.family j) = {0, 1} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases j <;> norm_num [sample]

private theorem containingOne : (Finset.univ.filter fun j : Fin 2 =>
    (1 : Fin 2) ∈ sample.family j) = {1} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases j <;> norm_num [sample]

example : ¬sample.FractionalCover (fun _ => 0) := by
  intro h
  have one_le := h.2 (1 : Fin 2)
  norm_num at one_le

example : sample.relaxationValue = 2 := by
  unfold Problem.relaxationValue
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨fractional, ⟨?_, ?_⟩, ?_⟩
    · intro j
      fin_cases j <;> norm_num [fractional]
    · intro i
      fin_cases i <;> norm_num [containingZero, containingOne, Finset.sum_insert, fractional]
    · norm_num [Fin.sum_univ_two, sample, fractional]
  · rintro _ ⟨x, hx, rfl⟩
    have one_le : 1 ≤ x 1 := by
      simpa only [containingOne, Finset.sum_singleton] using hx.2 (1 : Fin 2)
    have h := mul_le_mul_of_nonneg_left one_le (by norm_num : (0 : ℝ) ≤ 2)
    simpa [Fin.sum_univ_two, sample] using h

example : sample.optimum = 2 := by
  unfold Problem.optimum
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨{1}, ?_, by norm_num [Problem.cost, sample]⟩
    intro i
    refine ⟨1, by simp, ?_⟩
    fin_cases i <;> norm_num [sample]
  · rintro _ ⟨I, hI, rfl⟩
    have h1 : (1 : Fin 2) ∈ I := by
      obtain ⟨j, hj, hmem⟩ := hI (1 : Fin 2)
      fin_cases j
      · norm_num [sample] at hmem
      · exact hj
    have hcost : sample.cost I = 2 := by
      unfold Problem.cost
      rw [Finset.sum_eq_single 1]
      · norm_num [sample]
      · intro j _ hj
        fin_cases j
        · norm_num [sample]
        · exact (hj rfl).elim
      · exact fun hn => (hn h1).elim
    rw [hcost]

end Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
