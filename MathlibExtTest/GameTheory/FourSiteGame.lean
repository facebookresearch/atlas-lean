/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FourSiteGame
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.FourSiteGame

namespace MathlibExtTest.FourSiteGame

-- With no adjacency credit, the diagonal four-site game has value 1/4.
example : matrixGameValue (board 0) = 1 / 4 := by
  have h := (adjacency_value 0 (by constructor <;> norm_num)).1
  norm_num at h
  exact h

-- Distinguish one-step and two-step adjacency and check both boundary entries explicitly.
example (w : ℝ) : board w 0 0 = 1 ∧ board w 2 3 = w ∧ board w 3 1 = 0 ∧ board w 0 3 = 0 := by
  norm_num [board]

-- At full credit this non-reflection-invariant law is optimal for row but not for column.
private noncomputable def leftHeavy : StdSimplex ℝ (Fin 4) :=
  StdSimplex.ofWeights ![1 / 2, 0, 1 / 2, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_four])

example : IsMaximinStrategy (board 1) leftHeavy ∧ ¬IsMinimaxStrategy (board 1) leftHeavy := by
  rw [(full_credit_faces leftHeavy leftHeavy).2.1, (full_credit_faces leftHeavy leftHeavy).2.2]
  constructor
  · norm_num [leftHeavy]
  · intro e; have := e 2; norm_num [leftHeavy] at this

-- The same law is not optimal for row in the book's half-credit game.
example : ¬IsMaximinStrategy (board (1 / 2)) leftHeavy := by
  rw [(half_credit_solution leftHeavy leftHeavy).2.1]; intro e
  have := e 0; norm_num [leftHeavy] at this

end MathlibExtTest.FourSiteGame
