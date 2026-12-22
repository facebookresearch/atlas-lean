/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.VectorAdditionSystem
import Mathlib.Tactic.NormNum

/-!
# Tests for vector addition systems

Binary lengths, a one-dimensional system that counts down from `1`, the covering problem, and
boundedness of a system whose start vector is negative.

Source: C. Rackoff, *The covering and boundedness problems for vector addition systems*,
Theoretical Computer Science 6 (1978), 223–231, Section 2.
-/

namespace CSLibExtTest.Foundations.Semantics.VectorAdditionSystem

open Cslib Cslib.VectorAdditionSystem

example : bitLength 0 = 1 := by decide

example : bitLength 5 = 3 := by decide

example : bitLength (-4) = 3 := by decide

/-- The one-dimensional system with start vector `(1)` and addition set `{(-1)}`. -/
def countdown : VectorAdditionSystem 1 where
  dimension_pos := Nat.one_pos
  start := fun _ => 1
  addition := {fun _ => -1}

/-- The vector `(0)` is reachable in `countdown`, through the path `(1), (0)`. -/
example : (fun _ => 0) ∈ countdown.reachabilitySet := by
  refine ⟨[fun _ => 1, fun _ => 0], ⟨rfl, ?_⟩, rfl, ?_⟩
  · refine List.IsChain.cons_cons ?_ (List.IsChain.singleton _)
    simp only [countdown, Finset.mem_singleton]
    funext i
    simp
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> intro i <;> simp

/-- The vector `(1)` is coverable in `countdown`, so `(countdown, (1))` is a positive instance of
the covering problem. -/
example : (countdown, fun _ => 1) ∈ coveringProblem 1 :=
  countdown.reachabilitySet_subset_coverabilitySet
    (by simpa [countdown] using
      countdown.toNat_start_mem_reachabilitySet (fun _ => by simp [countdown]))

/-- A system whose start vector is negative reaches nothing, so it is bounded. -/
example : (⟨Nat.one_pos, fun _ => -1, ∅⟩ : VectorAdditionSystem 1) ∈ boundednessProblem 1 := by
  change Set.Finite _
  rw [reachabilitySet_eq_empty]
  · exact Set.finite_empty
  · intro h
    have := h 0
    simp at this

end CSLibExtTest.Foundations.Semantics.VectorAdditionSystem
