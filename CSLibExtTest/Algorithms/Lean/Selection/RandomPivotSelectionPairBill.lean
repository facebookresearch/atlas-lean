/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Selection.RandomPivotSelectionPairBill
public meta import CSLibExt.Algorithms.Lean.Selection.RandomPivotSelectionPairBill

open SelectBill
#guard (hull (0 : Fin 5) 2 4).card == 5
#guard (hull (2 : Fin 5) 1 4).card == 4
example : ¬billed (0 : Fin 3) 1 2 (Equiv.refl _) := by unfold billed live; decide
example : (∑ p : Equiv.Perm (Fin 3),if billed (0 : Fin 3) 1 2 p then (1:Rat) else 0)=
    Fintype.card (Equiv.Perm (Fin 3))*(2/3:Rat) := (mean (0 : Fin 3)).2.1 1 2 (by decide)
