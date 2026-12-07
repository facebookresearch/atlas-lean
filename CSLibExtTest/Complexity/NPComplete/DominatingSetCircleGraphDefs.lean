/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DominatingSetCircleGraphInstance) :
    dominatingSetCircleGraphDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingSetCircleGraphFeasible i := by
  simp [dominatingSetCircleGraphDec, bitDecode_bitEncode]

/-- The chords `(0, 2)` and `(1, 3)` interleave, so the first one dominates both. -/
private theorem crossing_dominated :
    (circleGraph [(0, 2), (1, 3)]).IsDominating ↑({0} : Finset (Fin 2)) := by
  intro v
  fin_cases v
  · exact Or.inl (by simp)
  · exact Or.inr ⟨0, by simp, by simp [circleGraph, SimpleGraph.fromRel_adj]⟩

/-- Two interleaving chords are dominated by one of them: accepted with `K = 1`. -/
example : dominatingSetCircleGraphDec
    (bitEncode (([(0, 2), (1, 3)], 1) : DominatingSetCircleGraphInstance)) = true := by
  have hw : WellFormed (([(0, 2), (1, 3)], 1) : DominatingSetCircleGraphInstance) := by
    unfold WellFormed; decide
  have hf : DominatingSetCircleGraphFeasible (([(0, 2), (1, 3)], 1) :
      DominatingSetCircleGraphInstance) := ⟨{0}, by decide, crossing_dominated⟩
  simp [dominatingSetCircleGraphDec, bitDecode_bitEncode, hw, hf]

/-- Nested chords do not interleave, so neither dominates the other and one vertex is not
enough: the well-formed instance is rejected with `K = 1`. -/
example : dominatingSetCircleGraphDec
    (bitEncode (([(0, 3), (1, 2)], 1) : DominatingSetCircleGraphInstance)) = false := by
  have hw : WellFormed (([(0, 3), (1, 2)], 1) : DominatingSetCircleGraphInstance) := by
    unfold WellFormed; decide
  have hf : ¬ DominatingSetCircleGraphFeasible (([(0, 3), (1, 2)], 1) :
      DominatingSetCircleGraphInstance) := by
    rintro ⟨D, hD, hdom⟩
    have noAdj : ∀ u v : Fin 2, ¬ (circleGraph [(0, 3), (1, 2)]).Adj u v := fun u v => by
      fin_cases u <;> fin_cases v <;> simp [circleGraph, SimpleGraph.fromRel_adj]
    have h0 : (0 : Fin 2) ∈ D := by
      rcases hdom 0 with h | ⟨u, -, hu⟩
      · exact h
      · exact absurd hu (noAdj u 0)
    have h1 : (1 : Fin 2) ∈ D := by
      rcases hdom 1 with h | ⟨u, -, hu⟩
      · exact h
      · exact absurd hu (noAdj u 1)
    have : ({0, 1} : Finset (Fin 2)) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    simp at this hD
    omega
  simp [dominatingSetCircleGraphDec, bitDecode_bitEncode, hw, hf]

/-- Raw endpoint pairs: a chord written as `(2, 0)` is malformed, although its one vertex is
dominated by itself. -/
example : DominatingSetCircleGraphFeasible (([(2, 0)], 1) : DominatingSetCircleGraphInstance) ∧
    ¬ WellFormed (([(2, 0)], 1) : DominatingSetCircleGraphInstance) := by
  refine ⟨⟨{0}, by decide, fun v => Or.inl ?_⟩, by unfold WellFormed; decide⟩
  fin_cases v; simp

/-- Two chords sharing the endpoint `0` are malformed, although both vertices together
dominate. -/
example : DominatingSetCircleGraphFeasible
      (([(0, 1), (0, 2)], 2) : DominatingSetCircleGraphInstance) ∧
    ¬ WellFormed (([(0, 1), (0, 2)], 2) : DominatingSetCircleGraphInstance) :=
  ⟨⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_coe.2 (Finset.mem_univ v))⟩,
    by unfold WellFormed; decide⟩

/-- A bound above the number of chords is malformed, although one chord dominates itself. -/
example : DominatingSetCircleGraphFeasible (([(0, 1)], 2) : DominatingSetCircleGraphInstance) ∧
    ¬ WellFormed (([(0, 1)], 2) : DominatingSetCircleGraphInstance) := by
  refine ⟨⟨{0}, by decide, fun v => Or.inl ?_⟩, by unfold WellFormed; decide⟩
  fin_cases v; simp

/-- The bound must be at least `1`, even for no chords. -/
example : DominatingSetCircleGraphFeasible (([], 0) : DominatingSetCircleGraphInstance) ∧
    ¬ WellFormed (([], 0) : DominatingSetCircleGraphInstance) :=
  ⟨⟨∅, le_rfl, fun v => v.elim0⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetCircleGraphDec [true] = false := by
  have h : bitDecode (α := DominatingSetCircleGraphInstance) [true] = none := rfl
  simp [dominatingSetCircleGraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
