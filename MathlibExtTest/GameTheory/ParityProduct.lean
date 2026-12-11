/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParityProduct
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open MathlibExt.GameTheory.ParityProduct MathlibExt.GameTheory.ZeroSumOptimal
open Matrix Convexity

-- A higher odd product pays the row player only when the sum is odd, not when both labels are odd.
example : payment 2 3 = 6 ∧ payment 3 3 = -9 ∧ payment 4 7 = 28 ∧ payment 0 9 = 0 := by
  norm_num [payment]

private noncomputable def law : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![3/5, 2/5] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

example : let A := !![(-4 : ℝ), 6; 6, -9]
    IsMaximinStrategy A law ∧ IsMinimaxStrategy A law ∧ ¬IsMaximinStrategy A (.single 0) := by
  intro A
  obtain ⟨matrix, _, row, col⟩ := two_three_solution law law
  obtain ⟨_, _, pureRow, _⟩ := two_three_solution (.single 0) law
  rw [matrix] at row col pureRow
  have w : law.weights 0 = 3 / 5 := by simp [law]
  refine ⟨row.mpr w, col.mpr w, ?_⟩
  intro h; have bad := pureRow.mp h; norm_num [StdSimplex.single] at bad

-- In a larger rank-one game two different optimal rows can have the same zero mean, one
-- a pure zero factor and another a lottery supported on the two nonzero factors.
example : let u := ![(-1 : ℝ), 0, 2]; let v := ![(1 : ℝ), -1]
    ∃ x y : StdSimplex ℝ (Fin 3), x ≠ y ∧ IsMaximinStrategy (vecMulVec u v) x ∧
      IsMaximinStrategy (vecMulVec u v) y := by
  intro u v
  let x : StdSimplex ℝ (Fin 3) := .single 1
  let y : StdSimplex ℝ (Fin 3) := StdSimplex.ofWeights ![2/3, 0, 1/3]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
  have opt (p : StdSimplex ℝ (Fin 3)) := (optimal_iff_zero_mean u v
    ⟨0, 2, by norm_num [u]⟩ ⟨1, 0, by norm_num [v]⟩ p (.single 0)).2.1
  refine ⟨x, y, ?_, (opt x).mpr ?_, (opt y).mpr ?_⟩
  · intro h; have hw := congrArg (fun p : StdSimplex ℝ (Fin 3) => p.weights 1) h
    norm_num [x, y, StdSimplex.single] at hw
  · norm_num [x, u, StdSimplex.single, dotProduct, Fin.sum_univ_three]
  · norm_num [y, u, dotProduct, Fin.sum_univ_three]
