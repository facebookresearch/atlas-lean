/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Data.List.BinaryAlternationBound

open List List.BinaryAlternation

-- Repetition in a forbidden word changes the sharp alternation bound.
example : IsGreatest {n | ∃ w : List Bool, ¬([false, false, false] <+ w) ∧ changes w = n} 4 :=
  greatest_changes_avoiding false [false, false]

example : IsGreatest {n | ∃ w : List Bool, ¬([false, true, false] <+ w) ∧ changes w = n} 2 :=
  greatest_changes_avoiding false [true, false]

-- Attainment: the alternating sequence starts at the opposite bit.
example : ¬([false, false, false] <+ alternating true 5) := by decide
example : [false, false, false] <+ alternating true 6 := by decide

example (n : ℕ) : [] <+ alternating false n := (sublist_alternating_iff [] false n).mpr (by
  simp [embeddingLength])
