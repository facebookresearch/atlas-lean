/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.PivotalCoalitions

/-!
# Tests for pivotal coalitions of each size

* In `[3; 2, 1, 1]` the player of weight `2` is critical for `{0, 1}` and for two coalitions of
  size `2`.
* In `[6; 4, 3, 1, 1, 1]` the count `6` of size-`3` coalitions for the player of weight `4`
  follows from the coalition counts.
* At size `0` no coalition is counted while the sum of coalition counts can be `1`, so the
  formula needs `1 ≤ c`.
* At quota `0` no coalition is counted while the empty coalition has weight at most `0 - 1`,
  so the image formula with `w(T) ≤ q - 1` needs `0 < q`; the strict bound `w(T) < q` works at
  quota zero.
-/

namespace PivotalCoalitionsTest

open PivotalCoalitions

example : ({0, 1} : Finset (Fin 3)) ∈ pivotalBin (fun j => if j = 0 then 2 else 1) 0 3 2 := by
  decide

example : pivotalCount (n := 3) (fun j => if j = 0 then 2 else 1) 0 3 2 = 2 := by
  decide

example :
    pivotalCount (n := 5) (fun j => if j = 0 then 4 else if j = 1 then 3 else 1) 0 6 3 = 6 := by
  rw [pivotalCount_eq_sum_coalitionCount _ _ _ (by decide)]
  decide

example :
    pivotalCount (n := 1) (fun _ => 1) 0 1 0 = 0 ∧
      ∑ x ∈ Finset.Ico (1 - 1) 1,
        CoalitionCounts.coalitionCount (n := 1) (fun _ => 1) 0 x (0 - 1) = 1 := by
  decide

example :
    pivotalBin (n := 1) (fun _ => 1) 0 0 1 = ∅ ∧
      ∅ ∈ ((Finset.univ.erase (0 : Fin 1)).powerset).filter
        (fun T => T.card = 1 - 1 ∧ 0 - 1 ≤ ∑ _j ∈ T, 1 ∧ ∑ _j ∈ T, 1 ≤ 0 - 1) := by
  decide

end PivotalCoalitionsTest
