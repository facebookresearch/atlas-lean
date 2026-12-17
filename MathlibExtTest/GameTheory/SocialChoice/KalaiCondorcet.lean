/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.KalaiCondorcet
import Mathlib.Tactic.NormNum

open BooleanCube
open scoped BigOperators

-- No neutrality assumption: always electing the first member of the fixed oriented pair
-- produces a social cycle, including with no voters.
example (n : ℕ) : (3 / 4 : ℝ) - (3 / 4) *
    boolNoiseStab (-1 / 3) (cubeVal ∘ (fun _ : BoolCube n => true)) = 0 := by
  rw [← probability_condorcet_winner_eq_noiseStab]; simp

-- Taking the ballot of one voter is transitive: there is always a winner.
example : (3 / 4 : ℝ) - (3 / 4) *
    boolNoiseStab (-1 / 3) (cubeVal ∘ (fun x : BoolCube 1 => x 0)) = 1 := by
  rw [← probability_condorcet_winner_eq_noiseStab]
  have topRank (r : Equiv.Perm (Fin 3)) :
      (decide (r 0 < r 1) = true ∧ decide (r 2 < r 0) = false) ∨
      (decide (r 1 < r 2) = true ∧ decide (r 0 < r 1) = false) ∨
      (decide (r 2 < r 0) = true ∧ decide (r 1 < r 2) = false) :=
    by decide +revert
  simp only [topRank, ite_true, Fintype.expect_const]
