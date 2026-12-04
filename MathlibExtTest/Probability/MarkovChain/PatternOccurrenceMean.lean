/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.PatternOccurrenceMean
import Mathlib.Tactic.NormNum

open WantedExt.Biology.ComputationalBiology.PatternOccurrenceMomentsWanted

private noncomputable def halfLaw : Bool → ℝ := fun _ => 1 / 2

private def flipStep (a b : Bool) : ℝ := if a = b then 0 else 1

private theorem stationaryFlip : IsStationaryChain halfLaw flipStep := by
  constructor
  · rw [Matrix.mem_rowStochastic_iff_sum]
    constructor
    · intro a b
      cases a <;> cases b <;> norm_num [Matrix.of_apply, flipStep]
    · intro a
      cases a <;> norm_num [Matrix.of_apply, Fintype.sum_bool, flipStep]
  · intro a
    norm_num [halfLaw]
  · norm_num [Fintype.sum_bool, halfLaw]
  · intro b
    cases b <;> norm_num [Fintype.sum_bool, halfLaw, flipStep]

private def word01 : Fin 2 → Bool := Fin.cons false (fun _ => true)

-- The two positive-weight paths match at different starts.
example : occurrences word01 (Fin.cons false (Fin.cons true (fun _ : Fin 1 => false))) = 1 := by
  decide

example : occurrences word01 (Fin.cons true (Fin.cons false (fun _ : Fin 1 => true))) = 1 := by
  decide

example : ∑ w : Fin 3 → Bool, markovProb halfLaw flipStep w * occurrences word01 w = 1 := by
  rw [expected_occurrences_markov halfLaw flipStep stationaryFlip 2 (by decide) word01 3
    (by decide)]
  norm_num [markovProb, word01, halfLaw, flipStep, Fin.prod_univ_one, Fin.cons_zero, Fin.cons_succ]

-- With a one-letter text and pattern there is exactly one possible start.
example :
    ∑ w : Fin 1 → Bool, markovProb halfLaw flipStep w * occurrences (fun _ : Fin 1 => true) w =
      (1 / 2 : ℝ) := by
  rw [expected_occurrences_markov halfLaw flipStep stationaryFlip 1 (by decide) (fun _ => true) 1
    (by decide)]
  norm_num [markovProb, halfLaw]
