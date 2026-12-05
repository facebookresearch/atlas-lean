/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.GreedyReversalGuarantee

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.GreedyReversalWanted

example (n : ℕ) {p : List ℤ} (hp : UValid n p) :
    (∀ rs, GreedyRun n p rs → rs.length ≤ ubreaks n p) ∧
      ∃ rs, GreedyRun n p rs ∧ applyAll p rs = identity n :=
  greedyRun_length_le_and_sorts n hp

example : applyAll [] [] = identity 0 := rfl

example : applyAll [2, 1] [(0, 1)] = identity 2 := rfl

example : removal 2 [2, 1] (0, 1) = 2 := rfl

-- Two ascending strips can require a neutral reversal first.
example : removal 6 [4, 5, 6, 1, 2, 3] (0, 2) = 0 := rfl

example : HasDecreasingStrip 6 (revBlock [4, 5, 6, 1, 2, 3] 0 2) :=
  ⟨1, by decide, by decide, Or.inr rfl⟩

-- The equal-score choices (0, 1) and (0, 3) illustrate the one-breakpoint tie.
example : removal 6 [2, 1, 5, 6, 3, 4] (0, 1) = 1 := rfl

example : removal 6 [2, 1, 5, 6, 3, 4] (0, 3) = 1 := rfl

example : HasDecreasingStrip 6 (revBlock [2, 1, 5, 6, 3, 4] 0 3) :=
  ⟨1, by decide, by decide, Or.inr rfl⟩
