/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule.Prefix

/-! Elapsed time depends on the set; previously accumulated cost need not. -/

namespace Cslib.Algorithms.Lean.IdealCompletionSchedule.PrefixTests

open MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

private def jobs : List (ℕ × ℕ) := [(8,1),(1,50),(1,3)]

example : elapsed jobs [0,2].toFinset = elapsed jobs [2,0].toFinset := by decide
example : WeightedCompletion jobs [0,2] = 35 ∧ WeightedCompletion jobs [2,0] = 12 := by decide
example : ¬ Ready [(0,1)] {2} 1 ∧ Ready [(0,1)] {0,2} 1 := by decide

example : Legal 3 [(0,1)] ([2,0] ++ [1]) := by
  apply legal_snoc.mpr; exact ⟨by unfold Legal; decide,by decide,by decide,by decide⟩

end Cslib.Algorithms.Lean.IdealCompletionSchedule.PrefixTests
