/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HockeyStickCompositionSum

/-! # Tests for the signed composition form of the generalized hockey stick identity -/

open Finset MetaMathlibExt

private def total (k n r : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), (((r + 1) * i + n).choose i : ℤ)

-- There is one composition at r = 0, not zero compositions.
example : hockeyCompositions 4 0 = {([] : List ℕ)} := by decide

example : total 4 2 0 = (7 : ℕ).choose 4 := by
  unfold total
  rw [sum_choose_succ_mul_add, show hockeyCompositions 4 0 = {([] : List ℕ)} by decide]
  decide

-- When k is too short for even the first possible part, the empty term supplies the whole sum.
example : total 0 5 3 = 1 ∧ total 1 2 4 = 8 := by
  unfold total
  rw [sum_choose_succ_mul_add 0 5 3, sum_choose_succ_mul_add 1 2 4]
  decide

-- At r = 2 the allowed parts are 2 and 3. Enumerate the lists independently:
-- at size 4 there is only (2, 2), and at size 5 there are both orders of 2 and 3.
private def fixture : Finset (List ℕ) := {[], [2], [3], [2, 2], [2, 3], [3, 2]}

example : hockeyCompositions 5 2 = fixture := by decide

example : total 5 0 2 = 4368 - 910 + 91 + 56 - 2 - 2 := by
  unfold total
  rw [sum_choose_succ_mul_add, show hockeyCompositions 5 2 = fixture by decide]
  decide

-- At k = 3, the terms have sizes 0, 2, 3. A strict cutoff loses the final +1;
-- an unsigned contribution changes -18 to +18; a unit weight changes -18 to -9.
example : total 3 0 2 = 120 - 18 + 1 := by
  unfold total
  rw [sum_choose_succ_mul_add]
  decide

example : total 3 0 2 ≠ 120 - 18 ∧ total 3 0 2 ≠ 120 + 18 + 1 ∧
    total 3 0 2 ≠ 120 - 9 + 1 := by decide
