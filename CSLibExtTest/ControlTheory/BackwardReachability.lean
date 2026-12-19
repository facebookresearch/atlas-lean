/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.BackwardReachability

open ControlTheory

private def advance : Cslib.FLTS ℕ Unit := ⟨fun x _ => x + 1⟩
private def beforeTwo : Set ℕ := {x | x < 2}

-- The endpoint may lie outside the guard: only the states at times 0 and 1 are checked.
example : 0 ∈ guardedBackward advance beforeTwo {2} 2 := by
  apply (mem_guardedBackward_iff advance beforeTwo {2} 0 2).mpr
  refine ⟨[(), ()], rfl, ?_, ?_⟩
  · exact Set.mem_singleton_iff.mpr rfl
  · intro k hk
    cases k with
    | zero => exact (by decide : 0 < 2)
    | succ k =>
      have h : k = 0 := by omega
      subst k
      exact (by decide : 1 < 2)

-- This run cannot take a third step: the state at time 2 would have to satisfy the guard.
example : 0 ∉ guardedBackward advance beforeTwo {3} 3 := by
  rintro ⟨_, ⟨⟩, _, ⟨⟩, hbad, _⟩
  exact (Nat.lt_irrefl 2) hbad

private def noInputs : Cslib.FLTS Bool Empty := ⟨fun _ u => nomatch u⟩

example : true ∈ guardedBackward noInputs ∅ {true} 0 := Set.mem_singleton_iff.mpr rfl

example : true ∉ guardedBackward noInputs Set.univ {true} 1 := by
  rintro ⟨_, u, _⟩
  exact u.elim
