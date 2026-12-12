/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.ComparisonParityForcesSort
public meta import CSLibExt.Complexity.BooleanFunctions.ComparisonParityForcesSort

open OrderParity Equiv
#guard (chain (Equiv.refl (Fin 4))).card == 3
#guard (chain (Equiv.refl (Fin 1))).card == 0
example : Fits {(0,2)} (Equiv.swap (0 : Fin 3) 1) := by unfold Fits; decide
example : ¬∀ q : Perm (Fin 3),Fits {(0,2)} q → Perm.sign q=Perm.sign (Equiv.refl (Fin 3)) := by
  intro h; have sub := (certificate (Equiv.refl (Fin 3)) {(0,2)} (by unfold Fits; decide)).1.1 h
  exact (by decide : ¬chain (Equiv.refl (Fin 3)) ⊆ {(0,2)}) sub
