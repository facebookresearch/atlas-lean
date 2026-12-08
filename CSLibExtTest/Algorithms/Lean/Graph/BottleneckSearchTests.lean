/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.Graph.BottleneckSearch

open Cslib.Algorithms.Lean.BottleneckSearch

/-! # Executable tests for lower-median bottleneck search -/

-- Delete the heavier shortcut when the selected lower edges already connect the endpoints.
#guard (bottleneckPathLinear (α := Nat)
  ⟨3, [⟨0, 1, 2⟩, ⟨1, 2, 4⟩, ⟨0, 2, 9⟩], 0, 2⟩).ret ==
    some (((4 : Nat) : WithBot Nat), [0, 1, 2])

-- Contract two separate low components, then recover the path in the original numbering.
#guard (bottleneckPathLinear (α := Nat)
  ⟨4, [⟨0, 1, 1⟩, ⟨2, 3, 2⟩, ⟨1, 2, 3⟩, ⟨0, 3, 8⟩], 0, 3⟩).ret ==
    some (((3 : Nat) : WithBot Nat), [0, 1, 2, 3])

-- Tied negative keys, a loop, a heavier parallel edge and isolated vertices are harmless.
#guard (bottleneckPathLinear (α := Int)
  ⟨50, [⟨0, 0, -50⟩, ⟨0, 1, -4⟩, ⟨0, 1, 10⟩, ⟨1, 2, -4⟩, ⟨2, 3, -4⟩,
    ⟨0, 3, 0⟩], 3, 0⟩).ret == some (((-4 : Int) : WithBot Int), [3, 2, 1, 0])

#guard (bottleneckPathLinear (α := Nat)
  ⟨4, [⟨0, 1, 1⟩, ⟨2, 3, 1⟩], 0, 3⟩).ret == none

#guard (bottleneckPathLinear (α := Nat) ⟨2, [⟨0, 2, 7⟩], 0, 1⟩).ret == none

#guard (bottleneckPathLinear (α := Int) ⟨3, [], 1, 1⟩).ret == some (⊥, [1])
#guard (bottleneckPathLinear (α := Int) ⟨3, [], 1, 1⟩).time == 1
#guard (bottleneckPathLinear (α := Int) ⟨3, [], 3, 3⟩).ret == none
