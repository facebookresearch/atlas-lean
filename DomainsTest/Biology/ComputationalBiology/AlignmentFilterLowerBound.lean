/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AlignmentFilterLowerBound
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases

/-!
# Tests for the alignment filtering lower bound

Concrete coordinates of `segmentInput` and `segmentsOf`, and positive and negative examples of
trees deciding the all-good problem and integer element distinctness. The two-coordinate
distinctness tree tests the sign of `x 0 - x 1`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.AlignmentFilterLowerBound

open MathlibExt.Algorithms.DominatedIntervalFilter Cslib.Algorithms.Lean.Geometry
open Domains.Biology.ComputationalBiology.AlignmentFilterLowerBound

def starts : Fin 2 → ℤ := ![1, 5]

def stops : Fin 2 → ℤ := ![3, 6]

def scores : Fin 2 → ℤ := ![7, 2]

theorem starts_le_stops : ∀ i, starts i ≤ stops i := by decide

/-- `segmentInput` puts starts, stops and scores in the three blocks of coordinates. -/
example : segmentInput starts stops scores (finProdFinEquiv (0, 1)) = 5 ∧
    segmentInput starts stops scores (finProdFinEquiv (1, 0)) = 3 ∧
    segmentInput starts stops scores (finProdFinEquiv (2, 0)) = 7 ∧
    segmentInput starts stops scores (finProdFinEquiv (2, 1)) = 2 := by
  simp [segmentInput, starts, stops, scores]

/-- The stop block is not the start block. -/
example : segmentInput starts stops scores (finProdFinEquiv (1, 0)) ≠ 1 := by
  simp [segmentInput, stops]

/-- `segmentsOf` reads segment `1` as `[5, 6]` with score `2`. -/
example : (segmentsOf starts stops scores starts_le_stops 1).start = 5 ∧
    (segmentsOf starts stops scores starts_le_stops 1).stop = 6 ∧
    (segmentsOf starts stops scores starts_le_stops 1).score = 2 := by
  decide

/-- On these segments the second one is good and the first one is not dominated either. -/
example : ¬ IsRedundant (segmentsOf starts stops scores starts_le_stops) 0 ∧
    ¬ IsRedundant (segmentsOf starts stops scores starts_le_stops) 1 := by
  decide

/-- With one segment, the tree answering yes everywhere decides the all-good problem. -/
example : DecidesAllGood (n := 1) (AlgebraicDecisionTree.leaf (N := 3 * 1) (d := 1) true) := by
  intro b e w h
  simp only [AlgebraicDecisionTree.run_leaf, true_iff]
  intro i hred
  obtain ⟨j, -, hlt⟩ := hred (b i) ⟨le_rfl, h i⟩
  rw [Subsingleton.elim j i] at hlt
  exact lt_irrefl _ hlt

/-- With two segments, answering yes everywhere fails on two copies of `[0, 0]` with scores `0`
and `1`. -/
example : ¬ DecidesAllGood (n := 2) (AlgebraicDecisionTree.leaf (N := 3 * 2) (d := 1) true) := by
  intro h
  have := (h ![0, 0] ![0, 0] ![0, 1] (by decide)).mp (by simp) 0
  exact this (by decide)

/-- With one segment, the tree answering no everywhere does not decide the all-good problem: the
single segment `[0, 0]` is good. -/
example : ¬ DecidesAllGood (n := 1) (AlgebraicDecisionTree.leaf (N := 3 * 1) (d := 1) false) := by
  intro h
  have := (h ![0] ![0] ![0] (by decide)).mpr (by decide)
  simp at this

/-- With one coordinate, answering yes everywhere decides integer element distinctness. -/
example : DecidesIntegerDistinctness (AlgebraicDecisionTree.leaf (N := 1) (d := 1) true) := by
  intro x
  simp only [AlgebraicDecisionTree.run_leaf, true_iff]
  exact Function.injective_of_subsingleton x

/-- With one coordinate, the tree answering no everywhere does not decide integer element
distinctness: every one-coordinate vector is injective. -/
example : ¬ DecidesIntegerDistinctness (AlgebraicDecisionTree.leaf (N := 1) (d := 1) false) := by
  intro h
  have := (h ![0]).mpr (Function.injective_of_subsingleton _)
  simp at this

/-- With two coordinates, answering yes everywhere fails on `(0, 0)`. -/
example : ¬ DecidesIntegerDistinctness (AlgebraicDecisionTree.leaf (N := 2) (d := 1) true) := by
  intro h
  have := (h ![0, 0]).mp (by simp)
  exact absurd (this (show (![0, 0] : Fin 2 → ℤ) 0 = ![0, 0] 1 from rfl)) (by decide)

/-- The order-one tree testing the sign of `x 0 - x 1`. -/
noncomputable def distinctTwo : AlgebraicDecisionTree 2 1 :=
  .branch (MvPolynomial.X 0 - MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X]))
    (.leaf true) (.leaf false) (.leaf true)

/-- It decides integer element distinctness on two coordinates. -/
example : DecidesIntegerDistinctness distinctTwo := by
  intro x
  have hinj : Function.Injective x ↔ x 0 ≠ x 1 := by
    constructor
    · intro h h01
      exact absurd (h h01) (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  rw [hinj]
  have e1 : MvPolynomial.eval (fun i => (x i : ℝ))
      (MvPolynomial.X 0 - MvPolynomial.X 1) < 0 ↔ x 0 < x 1 := by
    simp [sub_neg]
  have e2 : MvPolynomial.eval (fun i => (x i : ℝ))
      (MvPolynomial.X 0 - MvPolynomial.X 1) = 0 ↔ x 0 = x 1 := by
    simp [sub_eq_zero]
  simp only [distinctTwo, AlgebraicDecisionTree.run_branch, e1, e2]
  split_ifs with h1 h2 <;>
    simp only [AlgebraicDecisionTree.run_leaf, true_iff, Bool.false_eq_true, false_iff, not_not,
      ne_eq] <;> omega

/-- Its height is one. -/
example : distinctTwo.height = 1 := by
  simp [distinctTwo, AlgebraicDecisionTree.height_branch]

end DomainsTest.Biology.ComputationalBiology.AlignmentFilterLowerBound
