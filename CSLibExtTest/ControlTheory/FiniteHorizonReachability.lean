/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory of
this source tree.
-/

module

import CSLibExt.ControlTheory.FiniteHorizonReachability

open ControlTheory

private def decimalUpdate : Cslib.FLTS ℕ ℕ := ⟨fun x u => 10 * x + u⟩

-- The order of the two inputs matters: 1 then 2 gives 12, not 21.
example : ReachableIn decimalUpdate 2 0 12 := ⟨[1, 2], rfl, rfl⟩

example : ∃ y, ReachableIn decimalUpdate 1 0 y ∧ ReachableIn decimalUpdate 1 y 12 :=
  (reachableIn_add decimalUpdate 1 1 0 12).mp ⟨[1, 2], rfl, rfl⟩

-- The same finite path can be extended to a stream with a padding input.
example : ∃ input : ℕ → ℕ, trajectory decimalUpdate 0 input 2 = 12 :=
  (reachableIn_iff_exists_trajectory decimalUpdate 0 2 0 12).mp ⟨[1, 2], rfl, rfl⟩

private def noInput : Cslib.FLTS ℕ Empty := ⟨fun _ u => u.elim⟩

-- Finite reachability at horizon zero still makes sense for an empty input type.
example : ReachableIn noInput 0 7 7 := (reachableIn_zero noInput 7 7).mpr rfl

example : ¬ ∃ input : ℕ → Empty, trajectory noInput 7 input 0 = 7 := by
  rintro ⟨input, _⟩
  exact (input 0).elim
