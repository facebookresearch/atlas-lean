/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.UnequalLieSingletonConflictPrices
public meta import CSLibExt.Complexity.BooleanFunctions.UnequalLieSingletonConflictPrices

import Mathlib.Tactic
open NameCover Finset
example : near (fun i j : Fin 3 => i.val+j.val=2 ∧ i≠j) {0}={2} := by
  classical
  ext i; simp [near]; fin_cases i <;> decide
private def allowed (x y z : Nat) := 3≤x+y ∧ 2≤y+z
example (x y z : Nat) (h : allowed x y z) : 8≤2*x+3*y+2*z ∧
    (2*x+3*y+2*z=8 ↔ x=1 ∧ y=2 ∧ z=0) := by
  dsimp [allowed] at h; omega
