/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnyMatchGuessLateRevival
import Mathlib.Tactic

-- For a fixed assigned name count probe words that have not matched it yet.
-- Compute the hit-branch and miss-branch best guesses separately on 20 tickets.
private def silent (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (20-s)*silent s n
private def gain (n : ℕ) :=
  let names := [11,8,1]
  let yes := (names.map (fun s => s*(20^n-silent s n))).foldl max 0
  let no := (names.map (fun s => s*silent s n)).foldl max 0
  yes+no-11*20^n

example : 20*gain 2<gain 3 ∧ gain 4<20*gain 3 ∧ 20*gain 6<gain 7 ∧ gain 8<20*gain 7 := by decide
