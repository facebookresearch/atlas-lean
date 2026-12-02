/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.QueryMeasures

/-! # Tests for decision-tree depth and Boolean polynomial degree -/

namespace Cslib.QueryComplexity

open StatMech.OSSS

private def projection (x : BitString 2) : Bool := x 1

example : decisionTreeDepth projection = 1 := by
  apply Nat.le_antisymm
  · let t : DecisionTree (Fin 2) := .node 1 (.leaf true) (.leaf false)
    have h : Computes t projection := fun x => by cases h : x 1 <;> simp [t, projection, h,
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

-- Squaring a projection agrees on the cube, but violates the multilinearity hypothesis.
example (x : BitString 2) :
    MvPolynomial.eval (fun i => MvPolynomial.bit ℝ (x i)) (MvPolynomial.X 1 ^ 2) =
      MvPolynomial.eval (fun i => MvPolynomial.bit ℝ (x i)) (MvPolynomial.X 1) := by
  cases h : x 1 <;> simp [MvPolynomial.bit, h]

example : ¬ (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).degreeOf 1 ≤ 1 := by
  rw [MvPolynomial.degreeOf_X_self_pow]
  decide

end Cslib.QueryComplexity
