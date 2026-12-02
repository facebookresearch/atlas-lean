/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.AlgebraicDecisionTree
import Mathlib.Tactic.NormNum

/-!
# Tests for algebraic decision trees

A linear coordinate test exercises all three outcomes and decides a nontrivial set. A
constant test with unreachable children distinguishes structural height from the number
of internal nodes and the number of tests a run actually performs.
-/

namespace Cslib.Algorithms.Lean.Geometry.AlgebraicDecisionTree

private theorem coordinateDegree :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

private theorem constantDegree :
    (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_C (-1 : ℝ)).le.trans (Nat.zero_le 1)

private noncomputable def positiveChild : AlgebraicDecisionTree 1 1 :=
  branch (MvPolynomial.C (-1)) constantDegree (leaf true) (leaf false) (leaf false)

private noncomputable def tree : AlgebraicDecisionTree 1 1 :=
  branch (MvPolynomial.X 0) coordinateDegree (leaf true) (leaf false) positiveChild

private theorem positiveChild_run (x : Fin 1 → ℝ) : positiveChild.run x = (true, 1) := by
  rw [positiveChild, run_branch]
  norm_num [MvPolynomial.eval_C]

-- Negative, zero, and positive evaluation are three different paths.
example : tree.run (fun _ => -2) = (true, 1) := by
  rw [tree, run_branch]
  norm_num [MvPolynomial.eval_X]

example : tree.run (fun _ => 0) = (false, 1) := by
  rw [tree, run_branch]
  norm_num [MvPolynomial.eval_X]

example : tree.run (fun _ => 3) = (true, 2) := by
  rw [tree, run_branch]
  norm_num [MvPolynomial.eval_X, positiveChild_run]

example : tree.Decides {x | x 0 ≠ 0} := by
  rw [decides_iff]
  intro x
  rw [tree, run_branch]
  simp only [MvPolynomial.eval_X, Set.mem_ofPred_eq]
  rcases lt_trichotomy (x 0) 0 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [not_lt.2 h.le, h.ne', positiveChild_run]

-- Each implication in the equivalence rules out a different wrong answer.
example : ¬ (leaf (N := 1) (d := 1) true).Decides ∅ := by
  rw [decides_iff]
  intro h
  simpa using (h (fun _ => 0)).1 (by simp)

example : ¬ (leaf (N := 1) (d := 1) false).Decides Set.univ := by
  rw [decides_iff]
  intro h
  simpa using (h (fun _ => 0)).2 (Set.mem_univ _)

-- The root's value is always negative, but both other children contribute to the shape.
private noncomputable def unreachable : AlgebraicDecisionTree 1 1 :=
  branch (MvPolynomial.C (-1)) constantDegree (leaf false) tree positiveChild

private theorem unreachable_height : unreachable.height = 3 := by
  rw [unreachable, height_branch, tree, positiveChild]
  simp only [height_branch, height_leaf]
  decide

private theorem unreachable_run (x : Fin 1 → ℝ) : unreachable.run x = (false, 1) := by
  rw [unreachable, run_branch]
  norm_num [MvPolynomial.eval_C]

example (x : Fin 1 → ℝ) : (unreachable.run x).2 < unreachable.height := by
  rw [unreachable_run, unreachable_height]
  decide

end Cslib.Algorithms.Lean.Geometry.AlgebraicDecisionTree
