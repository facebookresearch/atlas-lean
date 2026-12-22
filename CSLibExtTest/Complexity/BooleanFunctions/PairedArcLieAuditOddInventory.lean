/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PairedArcLieAuditOddInventory
public meta import CSLibExt.Complexity.BooleanFunctions.PairedArcLieAuditOddInventory

import Mathlib.Tactic
open ArcStock
example : bank 2 1 0 (4:ZMod 5)=2 ∧ bank 2 1 0 0=2 ∧ bank 2 1 0 1=1 := by decide
