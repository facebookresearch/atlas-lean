/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.IntervalToggleTapeRepair
public meta import CSLibExt.Computability.Machines.IntervalToggleTapeRepair

open ToggleTape
#guard paint [(1,4),(2,5)] == {1,4}
#guard boundary ({1,4} : Finset Nat) == {1,2,4,5}
#guard paint [(1,2),(4,5)] == {1,4}
example : ¬(paint [(1,2),(2,4)]={1,2,3} ∧
    2*([(1,2),(2,4)] : List (Nat × Nat)).length=(boundary {1,2,3}).card) := by decide
#guard paint [(2,2)] == ∅
