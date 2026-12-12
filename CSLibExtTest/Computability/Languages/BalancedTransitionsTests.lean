/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.BalancedTransitions

/-! # Direction changes in a binary word -/

open Cslib.Language
open Cslib.Algorithms.Lean.StringMatching (occurrences)

example : ([] : List Bool) ∈ balancedTransitions := rfl
example : [false, true, true, false, true, false] ∈ balancedTransitions := by
  change (occurrences [false, true] _).length = (occurrences [true, false] _).length
  decide

-- Equal counts of letters are not sufficient: the direction changes need not balance.
example : [true, false] ∉ balancedTransitions := by
  change (occurrences [false, true] _).length ≠ (occurrences [true, false] _).length
  decide

-- Two upward changes and one downward change leave the endpoint at one.
example : let w := [false, false, true, false, true];
    (occurrences [false, true] w).length = 2 ∧ (occurrences [true, false] w).length = 1 := by decide

example {Q : Type} [Fintype Q] (D : DFA Bool Q) (h : D.accepts = balancedTransitions) :
    5 ≤ Fintype.card Q := balancedTransitions_state_count.2 D h

#print axioms Cslib.Language.binary_transition_counts
#print axioms Cslib.Language.balancedTransitions_state_count
