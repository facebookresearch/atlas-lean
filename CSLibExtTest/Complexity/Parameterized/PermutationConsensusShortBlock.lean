/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Parameterized.PermutationConsensusShortBlock

/-!
# Tests of the reduction of closest strings to short-block-move closest permutations

A bit string becomes a permutation with the pair `2i+1, 2i+2` swapped at the ones, and the
short-block-move distance between two such permutations is the Hamming distance.
-/

open Cslib.Complexity.PermutationConsensus
open Cslib.Complexity.PermutationConsensus.ShortBlock

example : lamFrom 0 [true, false, true] = [2, 1, 3, 4, 6, 5] := by decide

-- The rows machine builds the permutations of all rows.
example : rowsOfInst ([[true, false], [false, false]], 1) = ([[2, 1, 3, 4], [1, 2, 3, 4]], 1) := by
  decide

example : (tick4^[ticks [[true]]] ⟨[[true], []], [], 0, [], [], 7⟩).out = [[], [2, 1]] := by
  decide

-- Swapping a pair is one short block move.
example : within (.moves .shortBlock) [1, 2] [2, 1] 1 = true := by decide

-- Two swapped pairs need two moves, not one.
example : within (.moves .shortBlock) [1, 2, 3, 4] [2, 1, 4, 3] 2 = true := by decide

example : within (.moves .shortBlock) [1, 2, 3, 4] [2, 1, 4, 3] 1 = false := by decide

-- The closest string instance `{00, 11}` is feasible with radius `1` but not with radius `0`.
example :
    accepts (.moves .shortBlock) .closest none (rowsOfInst ([[false, false], [true, true]], 1)) =
      true :=
  (accepts_lam [[false, false], [true, true]] 1 (by simp) (by decide)).mpr
    ⟨[false, true], by decide, by decide⟩

example :
    accepts (.moves .shortBlock) .closest none (rowsOfInst ([[false, false], [true, true]], 0)) =
      false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨c, hc, hd⟩ :=
    (accepts_lam [[false, false], [true, true]] 0 (by simp) (by decide)).mp h
  have h1 := hd [false, false] (by simp)
  have h2 := hd [true, true] (by simp)
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩ <;> simp at hc
  cases a <;> cases b <;> simp at h1 h2
