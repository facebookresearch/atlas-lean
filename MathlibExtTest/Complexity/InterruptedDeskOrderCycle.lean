/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InterruptedDeskOrderCycle
import Mathlib.Tactic

-- Explore actual move-to-front transitions, then count the terminal search rank.
-- A different mixture of the demand tickets checks all three comparisons at once.
private def work (p : List ℕ) (s : List ℕ) : ℕ → ℕ
  | 0 => (([0,1,2]:List ℕ).map fun i => p[i]! * s.idxOf i).sum
  | n+1 => (([0,1,2]:List ℕ).map fun i => p[i]! * work p (i::s.erase i) n).sum
private def total (s : List ℕ) (n : ℕ) :=
  6*work [2,4,3] s n+14*work [7,1,1] s n+work [2,1,6] s n
private def fav (i n : ℕ) := let j := (i+1)%3; let k := (i+2)%3
  decide (total [i,j,k] n < total [j,i,k] n)

example : ([0,1,2]:List ℕ).all (fav · 2) ∧ fav 0 3=false ∧
    ([0,1,2]:List ℕ).all (fav · 4) := by decide
