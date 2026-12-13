/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ClosedSeekShortcutSignBlocks
public meta import CSLibExt.Computability.Machines.ClosedSeekShortcutSignBlocks

import Mathlib.Tactic
open SeekBlock Finset
private def x : Fin 4 → ℤ := ![1,-1,2,-2]
private def y : Fin 4 → ℤ := ![-1,1,2,-2]
-- Flip just one zero-net block; the two paired savings and all four complementary bills survive.
example : (∑ i,y i)=0 ∧ (∀ i,outside 3 x i=outside 3 y i) ∧
    joint 3 (x 0) (x 1)=joint 3 (y 0) (y 1) ∧ joint 3 (x 2) (x 3)=joint 3 (y 2) (y 3) := by decide
