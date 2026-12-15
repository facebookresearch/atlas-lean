/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EventualEqualityQuotient

open Function

private def tick (x : ℕ × Bool) : ℕ × Bool := (x.1 + 1, false)

private theorem first_comm : Semiconj (Prod.fst : ℕ × Bool → ℕ) tick Nat.succ := fun _ ↦ rfl

-- A common step erases the flag.
example : eventualEqualityClass tick (0, false) = eventualEqualityClass tick (0, true) :=
  (eventualEqualityClass_eq_iff tick _ _).mpr ⟨1, rfl⟩

-- The natural-number coordinate still distinguishes classes. The induced
-- injective map is not surjective: it cannot hit a class with coordinate zero.
example : ¬ Surjective (eventualEqualityMap tick) := by
  obtain ⟨d, eq, comm, _⟩ := existsUnique_eventualEqualityFactor tick Nat.succ Prod.fst
    first_comm (fun _ _ h ↦ Nat.succ.inj h)
  intro onto
  obtain ⟨q, hq⟩ := onto (eventualEqualityClass tick (0, false))
  have impossible : Nat.succ (d q) = 0 := by
    calc
      Nat.succ (d q) = d (eventualEqualityMap tick q) := (comm q).symm
      _ = d (eventualEqualityClass tick (0, false)) := congrArg d hq
      _ = 0 := eq _
  exact Nat.succ_ne_zero _ impossible

example : Injective (eventualEqualityMap tick) := eventualEqualityMap_injective tick
