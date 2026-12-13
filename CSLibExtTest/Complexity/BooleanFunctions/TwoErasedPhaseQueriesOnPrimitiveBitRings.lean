/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.TwoErasedPhaseQueriesOnPrimitiveBitRings
public meta import CSLibExt.Complexity.BooleanFunctions.TwoErasedPhaseQueriesOnPrimitiveBitRings

import Mathlib.Tactic
open PhaseMask Finset

example : move (1 : ZMod 4) {0,1} = {1,2} := by decide
example : ¬∃ S : Finset (ZMod 4), S.card=2 ∧ (∀ t, move t S=S → t=0) ∧
    ∀ x, x≠0 → x≠1 → (x∈S ↔ x∈move 1 S) := by
  rw [hidden (0 : ZMod 4) 1 1 2 (by decide) (by decide) (by decide)]; decide
