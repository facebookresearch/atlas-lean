/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringCircleGraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringCircleGraphInstance) :
    graphColoringCircleGraphDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoringCircleGraphFeasible i := by
  simp [graphColoringCircleGraphDec, bitDecode_bitEncode]

/-- Two chords are adjacent exactly when their endpoints interleave, in either order. -/
private theorem circleGraph_adj (C : List (ℕ × ℕ)) (j k : Fin C.length) :
    (circleGraph C).Adj j k ↔ j ≠ k ∧ ((C[j].1 < C[k].1 ∧ C[k].1 < C[j].2 ∧ C[j].2 < C[k].2) ∨
      (C[k].1 < C[j].1 ∧ C[j].1 < C[k].2 ∧ C[k].2 < C[j].2)) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Every graph on `K` vertices has a proper coloring with `K` colors. -/
private theorem colorable_self (C : List (ℕ × ℕ)) : (circleGraph C).Colorable C.length :=
  ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩

/-- The crossing chords `(0, 2)` and `(1, 3)` are adjacent. -/
example : (circleGraph [(0, 2), (1, 3)]).Adj 0 1 := (circleGraph_adj _ _ _).2 (by decide)

/-- The nested chords `(0, 3)` and `(1, 2)` do not cross, so they are not adjacent. -/
example : ¬ (circleGraph [(0, 3), (1, 2)]).Adj 0 1 := fun h =>
  absurd ((circleGraph_adj _ _ _).1 h) (by decide)

/-- Two nested chords form two isolated vertices, so one color suffices: the decision problem
accepts the bound `1`. -/
example : graphColoringCircleGraphDec (bitEncode (([(0, 3), (1, 2)],
    1) : GraphColoringCircleGraphInstance)) = true := by
  have hw : WellFormed (([(0, 3), (1, 2)], 1) : GraphColoringCircleGraphInstance) :=
      by unfold WellFormed; decide
  have hf : GraphColoringCircleGraphFeasible (([(0, 3), (1, 2)],
      1) : GraphColoringCircleGraphInstance) := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => ?_⟩
    rw [circleGraph_adj] at h
    revert h
    revert u v
    decide
  simp [graphColoringCircleGraphDec, bitDecode_bitEncode, hw, hf]

/-- Two crossing chords are adjacent, so one color does not suffice: the decision problem rejects
the bound `1`. -/
example : WellFormed (([(0, 2), (1, 3)], 1) : GraphColoringCircleGraphInstance) ∧
    graphColoringCircleGraphDec (bitEncode (([(0, 2), (1, 3)],
        1) : GraphColoringCircleGraphInstance)) = false := by
  have hf : ¬ GraphColoringCircleGraphFeasible (([(0, 2), (1, 3)],
      1) : GraphColoringCircleGraphInstance) := by
    rintro ⟨c⟩
    exact c.valid ((circleGraph_adj _ 0 1).2 (by decide)) (Subsingleton.elim _ _)
  exact ⟨by unfold WellFormed; decide, by simp [graphColoringCircleGraphDec, bitDecode_bitEncode,
      hf]⟩

/-- Two crossing chords are colored with two colors: the decision problem accepts the bound
`2`. -/
example : graphColoringCircleGraphDec (bitEncode (([(0, 2), (1, 3)],
    2) : GraphColoringCircleGraphInstance)) = true := by
  have hw : WellFormed (([(0, 2), (1, 3)], 2) : GraphColoringCircleGraphInstance) :=
      by unfold WellFormed; decide
  have hf : GraphColoringCircleGraphFeasible (([(0, 2), (1, 3)],
      2) : GraphColoringCircleGraphInstance) :=
    colorable_self [(0, 2), (1, 3)]
  simp [graphColoringCircleGraphDec, bitDecode_bitEncode, hw, hf]

/-- Three pairwise crossing chords form a triangle, which has no proper `2`-coloring: the decision
problem rejects the bound `2`. -/
example : WellFormed (([(0, 3), (1, 4), (2, 5)], 2) : GraphColoringCircleGraphInstance) ∧
    graphColoringCircleGraphDec (bitEncode (([(0, 3), (1, 4), (2, 5)],
        2) : GraphColoringCircleGraphInstance)) = false := by
  have hadj : ∀ a b : Fin 3, a ≠ b → (circleGraph [(0, 3), (1, 4), (2, 5)]).Adj a b := by
    intro a b hab
    rw [circleGraph_adj]
    revert hab
    revert a b
    decide
  have hf : ¬ GraphColoringCircleGraphFeasible (([(0, 3), (1, 4), (2, 5)],
      2) : GraphColoringCircleGraphInstance) := by
    rintro ⟨c⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact c.valid (hadj a b hab) he
  exact ⟨by unfold WellFormed; decide, by simp [graphColoringCircleGraphDec, bitDecode_bitEncode,
      hf]⟩

/-- A chord written with its endpoints reversed is malformed, though one color suffices for it. -/
example : GraphColoringCircleGraphFeasible (([(2, 0)], 1) : GraphColoringCircleGraphInstance) ∧
    ¬ WellFormed (([(2, 0)], 1) : GraphColoringCircleGraphInstance) :=
  ⟨colorable_self [(2, 0)], by unfold WellFormed; decide⟩

/-- Chords sharing the endpoint `2` are malformed, though two colors suffice for them. -/
example : GraphColoringCircleGraphFeasible (([(0, 2), (2, 4)],
    2) : GraphColoringCircleGraphInstance) ∧
    ¬ WellFormed (([(0, 2), (2, 4)], 2) : GraphColoringCircleGraphInstance) :=
  ⟨colorable_self [(0, 2), (2, 4)], by unfold WellFormed; decide⟩

/-- No chords and no colors is feasible (there is nothing to color), but `K` must be positive. -/
example : GraphColoringCircleGraphFeasible (([], 0) : GraphColoringCircleGraphInstance) ∧
    ¬ WellFormed (([], 0) : GraphColoringCircleGraphInstance) :=
  ⟨colorable_self [], by unfold WellFormed; decide⟩

/-- One chord with two colors is feasible, but `K` may not exceed the number of chords. -/
example : GraphColoringCircleGraphFeasible (([(0, 1)], 2) : GraphColoringCircleGraphInstance) ∧
    ¬ WellFormed (([(0, 1)], 2) : GraphColoringCircleGraphInstance) :=
  ⟨(colorable_self [(0, 1)]).mono (by decide), by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphColoringCircleGraphDec [true] = false := by
  have h : bitDecode (α := GraphColoringCircleGraphInstance) [true] = none := rfl
  simp [graphColoringCircleGraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCircleGraph
