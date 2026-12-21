/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ClocklessMemoryOfTypeFairPrefixExtractors
public meta import CSLibExt.Algorithms.Lean.Probability.ClocklessMemoryOfTypeFairPrefixExtractors

import Mathlib.Tactic
open ExtractorClock

example : (stock 2,stock 3,stock 4) = (2,4,2) := by decide
example : (bank 3 1).count none = 1 ∧ (bank 4 1).count none = 0 := by decide

/-- `live` on a two-state reader: from state `0`, bit `false` stops and bit `true` moves to state
`1`; from state `1`, both bits return to state `1`. -/
def twoState : Fin 2 → Bool → Option (Fin 2)
  | 0, false => none
  | 0, true => some 1
  | 1, _ => some 1

example : (live twoState 0 0, live twoState 1 0, live twoState 2 0, live twoState 3 0) =
    (1, 1, 2, 4) := by decide

example : (live twoState 1 1, live twoState 2 1) = (2, 4) := by decide

/-- `fair_count_none_ge` on an odd class: a fair labelling of three entries leaves one open. -/
example : 1 ≤ ([some false, some true, none] : List (Option Bool)).count none :=
  (fair_count_none_ge [some false, some true, none] (by decide)).2
