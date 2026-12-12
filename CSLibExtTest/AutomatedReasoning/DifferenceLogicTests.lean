/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.DifferenceLogic
import Mathlib.Tactic.NormNum

/-!
# Difference logic and negative cycles: regressions

Use the criterion in both directions on small constraint sets over `ℚ` and `ℤ`, clear the
denominators of a concrete rational cycle, and count the relaxation checks of Bellman-Ford on
an extended graph.
-/

namespace CSLibExtTest.AutomatedReasoning.DifferenceLogic

open Cslib.Algorithms.Lean.BellmanFord
open Cslib.DifferenceLogicWanted

/-- `x₀ - x₁ ≤ 1/2` and `x₁ - x₀ ≤ -2/3`: the two atoms form a cycle of weight `-1/6`. -/
private def badRat : List (Fin 2 × Fin 2 × ℚ) := [(0, 1, 1 / 2), (1, 0, -2 / 3)]

private theorem badRat_cycle : IsRatPath badRat 0 0 badRat := by
  simp [IsRatPath, badRat]

-- The rational criterion rules out every solution once a negative cycle is exhibited.
example : ¬ ∃ v : Fin 2 → ℚ, v 0 = 0 ∧ ∀ a ∈ badRat, v a.1 - v a.2.1 ≤ a.2.2 := by
  intro h
  refine ((difference_logic_negative_cycle 2).1.1 badRat 0).mp h ⟨0, badRat, badRat_cycle,
    by simp [badRat], ?_⟩
  norm_num [ratPathWeight, badRat]

-- A solution certifies that no cycle is negative.
example : ¬ ∃ (base : Fin 2) (cyc : List (Fin 2 × Fin 2 × ℚ)),
    IsRatPath [(0, 1, 1 / 2), (1, 0, -1 / 2)] base base cyc ∧ cyc ≠ [] ∧
      ratPathWeight cyc < 0 := by
  refine ((difference_logic_negative_cycle 2).1.1 _ 0).mp
    ⟨fun i => -((i : ℕ) : ℚ) / 2, by simp, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> norm_num

-- Scaling the rational cycle by the common denominator `6` multiplies its weight by `6`.
example : ((pathWeight (badRat.map (scaleRatAtom 6)) : Int) : ℚ) = -1 := by
  have h := ((difference_logic_negative_cycle 2).1.2.2 badRat 6 (by norm_num) (by
    intro a ha
    simp only [badRat, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨3, by norm_num⟩
    · exact ⟨-4, by norm_num⟩)).2 0 badRat badRat_cycle
  rw [h]
  norm_num [ratPathWeight, badRat]

/-- `x₀ - x₁ ≤ 1`, `x₁ - x₂ ≤ 1` and `x₂ - x₀ ≤ -3` over `ℤ`. -/
private def badInt : List (Edge 3) := [⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 0, -3⟩]

private def badExt : List (Edge 4) :=
  (badInt.map fun e => (⟨Fin.castSucc e.source, Fin.castSucc e.target, e.weight⟩ : Edge 4)) ++
    ((List.finRange 3).map fun v => (⟨Fin.last 3, Fin.castSucc v, 0⟩ : Edge 4))

-- Bellman-Ford from the added vertex reports a negative cycle.
example : ∃ w, (bellmanFord badExt (Fin.last 3)).ret = Result.negativeCycle w := by
  refine (((difference_logic_negative_cycle 3).2 badInt badExt rfl).1).mpr
    ⟨0, badInt, ?_, by simp [badInt], by decide⟩
  simp [IsWeightedPath, badInt]

-- It makes `(3 + 1) * (3 + 3)` relaxation checks.
example : (bellmanFord badExt (Fin.last 3)).time.relaxationChecks = 24 :=
  ((difference_logic_negative_cycle 3).2 badInt badExt rfl).2

-- The integer criterion then rules out every solution.
example : ¬ ∃ v : Fin 3 → Int, v 0 = 0 ∧
    ∀ e ∈ badInt, v e.source - v e.target ≤ e.weight := by
  intro h
  refine ((difference_logic_negative_cycle 3).1.2.1 badInt 0).mp h ⟨0, badInt, ?_,
    by simp [badInt], by decide⟩
  simp [IsWeightedPath, badInt]

end CSLibExtTest.AutomatedReasoning.DifferenceLogic
