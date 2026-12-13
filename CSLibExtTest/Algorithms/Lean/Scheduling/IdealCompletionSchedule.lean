/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule
meta import CSLibExt.Algorithms.Lean.Scheduling.IdealCompletionSchedule
import Mathlib.Data.List.Permutation

/-! A low-weight precursor unlocks a valuable successor, defeating Smith's rule on ready jobs. -/

namespace Cslib.Algorithms.Lean.IdealCompletionSchedule.Tests

open MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

private def jobs : List (ℕ × ℕ) := [(8,1),(1,50),(1,3)]
private def P : List (ℕ × ℕ) := [(0,1)]

-- Check every permutation directly against the original positional and cost predicates.
example : PrecedenceWeightedCompletionFeasible (jobs,P,488) ∧
    ¬ PrecedenceWeightedCompletionFeasible (jobs,P,487) := by
  refine ⟨⟨[0,1,2],List.Perm.refl _,by decide,by decide⟩,?_⟩
  rintro ⟨l,perm,before,cost⟩
  have all : ∀ s ∈ (List.range 3).permutations', s.idxOf 0 < s.idxOf 1 →
      488 ≤ WeightedCompletion jobs s := by decide
  change WeightedCompletion jobs l ≤ 487 at cost
  have lower := all l (List.mem_permutations'.mpr perm) (before (0,1) (by decide)); omega

private def check : IO Unit := do
  unless solve jobs P == some (488,[0,1,2]) && WeightedCompletion jobs [2,0,1] == 512 do
    throw (IO.userError "highest available weight/duration ratio is not globally optimal")
  unless solve jobs (P ++ P) == solve jobs P && (solve jobs [(0,1),(1,2),(2,0)]).isNone do
    throw (IO.userError "duplicate arcs versus a cycle")
  unless (solve [(1,1)] [(0,9)]).isNone && (solve [(1,1)] [(0,0)]).isNone do
    throw (IO.userError "out-of-range arcs and self-loops are malformed")
  unless solve [] [] == some (0,[]) && (solve [(0,5),(2,0)] [(1,0)]).map Prod.fst == some 10 do
    throw (IO.userError "empty order, zero processing time, or zero weight")

#eval check

end Cslib.Algorithms.Lean.IdealCompletionSchedule.Tests
