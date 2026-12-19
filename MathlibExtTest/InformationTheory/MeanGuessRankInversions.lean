/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MeanGuessRankInversions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- An order placing the lightest of three symbols before the heaviest cannot tie
-- the optimum, regardless of the position of the middle symbol.
example : let p : Fin 3 → ℝ := ![1/2,1/3,1/6]
    ∀ r : Equiv.Perm (Fin 3), r 2 < r 0 →
      (2/3 : ℝ) < ∑ i, p i * ((r i).val : ℝ) := by
  intro p r hinv
  have sorted : Antitone p := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [p] at *
  have h := (mean_guess_rank_inversions p sorted r).2
  have v : (∑ i, p i * (i.val : ℝ)) = 2/3 := by norm_num [p,Fin.sum_univ_three]
  rw [←v]; apply lt_of_le_of_ne h.1
  intro e
  have z := h.2.mp e.symm 0 2 (by decide) hinv
  norm_num [p] at z
