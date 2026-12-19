/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.SingleMachine.ShortestProcessingTime

/-!
# Tests for shortest processing time first

Swapping the two jobs of a two-job schedule changes the total completion time by the difference
of their processing times, and an order of nondecreasing processing time is at least as good as
any feasible schedule, idle time included.
-/

open Cslib.Scheduling.SingleMachine

namespace CSLibExtTest.Scheduling.SingleMachine.ShortestProcessingTimeTests

example (p : Bool → ℝ) :
    totalWeightedCompletionTime p 1 [true, false] -
        totalWeightedCompletionTime p 1 [false, true] = p true - p false :=
  (totalCompletionTime_swap p (l₁ := []) (l₂ := []) (a := false) (b := true)
    ⟨by simp, fun j => by cases j <;> simp⟩).1

example {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (σ τ : List J) (s : J → ℝ) (hσ : IsSchedule σ) (hord : σ.Pairwise fun i j => p i ≤ p j)
    (hτ : IsSchedule τ) (h0 : ∀ a ∈ τ.head?, 0 ≤ s a)
    (hch : τ.IsChain fun i j => s i + p i ≤ s j) :
    ∑ j, completionTime p σ j ≤ ∑ j, (s j + p j) :=
  (spt_minimizes_totalCompletionTime hp).2 σ τ s hσ hord hτ h0 hch

end CSLibExtTest.Scheduling.SingleMachine.ShortestProcessingTimeTests
