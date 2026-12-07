/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.QueryMeasures

/-! # Tests for decision-tree depth and output-specific certificate complexity -/

namespace Cslib.QueryComplexity

open StatMech.OSSS

private def projection (x : BitString 2) : Bool := x 1

example : decisionTreeDepth projection = 1 := by
  apply Nat.le_antisymm
  · let t : DecisionTree (Fin 2) := .node 1 (.leaf true) (.leaf false)
    have h : t.Computes projection := fun x => by cases h : x 1 <;> simp [t, projection, h,
      DecisionTree.eval]
    exact decisionTreeDepth_le h
  · obtain ⟨t, h, ht⟩ := exists_tree_decisionTreeDepth projection
    rw [← ht]
    cases t with
    | leaf b =>
      have hf := h (fun _ => false)
      have ht := h (fun _ => true)
      exact (Bool.false_ne_true (hf.symm.trans ht)).elim
    | node i a b => simp [DecisionTree.depth]

private def conjunction (x : BitString 2) : Bool := x 0 && x 1

-- Zero has a one-bit certificate, whereas one requires fixing both bits.
example : certificateComplexityFor conjunction false = 1 := by decide +kernel
example : certificateComplexityFor conjunction true = 2 := by decide +kernel

example : 2 ≤ decisionTreeDepth conjunction := by
  have h : certificateComplexity conjunction = 2 := by
    rw [certificateComplexity_eq_max]
    decide +kernel
  calc
    2 = certificateComplexity conjunction := h.symm
    _ ≤ decisionTreeDepth conjunction := certificateComplexity_le_decisionTreeDepth conjunction

example : certificateComplexityFor (fun _ : BitString 0 => true) false = 0 :=
  certificateComplexityFor_eq_zero_of_absent (fun _ => by decide)

private def selector (x : BitString 3) : Bool := if x 0 then x 1 else x 2

-- Every coordinate is relevant, so a fixed list of coordinates must include all three.
example : ∀ i : Fin 3, ∃ x : BitString 3,
    selector (Function.update x i (!x i)) ≠ selector x := by decide +kernel

-- An adaptive tree asks the selector bit and only the chosen data bit.
example : decisionTreeDepth selector = 2 := by
  apply Nat.le_antisymm
  · let t : DecisionTree (Fin 3) := .node 0
      (.node 1 (.leaf true) (.leaf false)) (.node 2 (.leaf true) (.leaf false))
    have ht : t.Computes selector := by
      intro x
      cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
        simp [t, selector, DecisionTree.eval, h₀, h₁, h₂]
    simpa [t, DecisionTree.depth] using decisionTreeDepth_le ht
  · let x : BitString 3 := fun i => i == 1
    have hx : 2 ≤ certificateComplexityAt selector x := by decide +kernel
    exact hx.trans ((certificateComplexityAt_le_certificateComplexity selector x).trans
      (certificateComplexity_le_decisionTreeDepth selector))

end Cslib.QueryComplexity
