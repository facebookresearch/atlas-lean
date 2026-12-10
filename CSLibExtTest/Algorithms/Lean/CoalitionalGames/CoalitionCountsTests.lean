/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.CoalitionCounts

/-!
# Tests for coalition counts

* A count is the number of elements of its bin.
* For weights `(2, 1, 1)`, excluding the player of weight `2`, two coalitions have weight `1` and
  size `1`.
-/

namespace CoalitionCountsTest

open CoalitionCounts

example {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) :
    coalitionCount w i x c = (coalitionBin w i x c).card :=
  rfl

example : coalitionCount (n := 3) (fun j => if j = 0 then 2 else 1) 0 1 1 = 2 := by
  decide

end CoalitionCountsTest
