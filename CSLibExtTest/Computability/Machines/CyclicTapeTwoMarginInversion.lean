/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CyclicTapeTwoMarginInversion
public meta import CSLibExt.Computability.Machines.CyclicTapeTwoMarginInversion

open PhaseMargin
private def zig (i : ZMod 2) : Int := i.val
example : Fits zig 0 0 1 := by unfold Fits; decide
example : ¬Fits zig 1 0 1 := by intro h; have e := (h 1).1; contradiction
