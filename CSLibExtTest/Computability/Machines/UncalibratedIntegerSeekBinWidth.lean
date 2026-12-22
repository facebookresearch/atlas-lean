/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.UncalibratedIntegerSeekBinWidth
public meta import CSLibExt.Computability.Machines.UncalibratedIntegerSeekBinWidth

import Mathlib.Tactic
open SeekBin
example : ¬∃ x : Nat → Nat, x 0=0 ∧ Monotone x ∧ (∀ i<4, bins x 3 i (i+1)=0) ∧
    bins x 3 0 4=3 := fun h => (by decide : ¬4≤3) ((sharp 4 3 (by decide) (by decide)).1 h)
