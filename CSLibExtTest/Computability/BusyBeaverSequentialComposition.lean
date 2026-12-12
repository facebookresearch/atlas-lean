/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.BusyBeaverSequentialComposition

open Cslib.BusyBeaver Cslib.BusyBeaverWanted

-- With no states in the first phase, the second phase starts on the untouched blank tape.
example {b : ℕ} (M : Machine 0) (M' : Machine b) :
    ∃ N : Machine (0 + b), ∀ t, (run N t).tape = (run M' t).tape := by
  obtain ⟨N, _, _, h⟩ := sequentialComposition_wanted 0 b M M'
  have hz : HaltsWithin M 0 := rfl
  have hM : Halts M := ⟨0, hz⟩
  have hT : haltTime M hM = 0 := Nat.eq_zero_of_le_zero (haltTime_le M hM hz)
  refine ⟨N, fun t => ?_⟩
  have e := (h hM).2.1 t
  simpa only [hT, Nat.zero_add, run, Function.iterate_zero_apply, initial] using
    congrArg Config.tape e
