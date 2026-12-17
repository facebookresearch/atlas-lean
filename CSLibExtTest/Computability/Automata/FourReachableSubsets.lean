/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.FourReachableSubsets

/-! # Closure timing and reachability checks for the subset table -/

namespace CSLibExtTest.FourReachableSubsets

open ReachableSubsets

-- The unreachable singleton at mask one on `a` goes just to state two. Closing this
-- singleton before the step would instead add a predecessor and wrongly give mask seven.
example : next 1 false = 4 ∧ next 3 false = 7 := by decide

-- The initial epsilon step accepts the empty word; `b` alone reaches the dead subset.
example : [] ∈ source.accepts ∧ [true] ∉ source.accepts := by
  rw [← trimmed_correct.1]
  change trimmed.eval [] ≠ 3 ∧ ¬ trimmed.eval [true] ≠ 3
  decide

example : ¬ ∃ w : List Bool, w.foldl next 3 = 5 := by rw [reachable_masks.2]; decide

-- Of the two noninitial live subsets, one rejects ab and the other accepts it.
example : trimmed.evalFrom 1 [false,true] ≠ 3 ∧ trimmed.evalFrom 2 [false,true] = 3 := by decide

end CSLibExtTest.FourReachableSubsets
