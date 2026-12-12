/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveLieBudgetVerdictPolicy
public meta import MathlibExt.Complexity.AdaptiveLieBudgetVerdictPolicy

open LiePolicy
private def table (_ : Unit) (x : Bool) := x
private def S : Finset (Bool × Nat) := {(false,1),(true,1)}
#guard !(win table id 2 S)
#guard win table id 3 S
#guard win table id 0 (∅ : Finset (Bool × Nat))
example : ¬∃ t : Policy Unit,depth t≤2 ∧ Correct table id S t := by
  rw [←LiePolicy.exact]; decide
