/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InterruptedDeskOrderCycle
import Mathlib.Tactic

-- Explore actual move-to-front transitions, then count the terminal search rank (0-based).
-- The regimes are those of the theorem's witness, with every rate multiplied by 9 and the
-- weights $(6,13,1)/20$ multiplied by 20, so `total s n` is $20\cdot 9^{n+1}$ times the
-- expected search cost of the next request after `n` warm-ups from the list `s`.
private def work (p : List ℤ) (s : List ℕ) : ℕ → ℤ
  | 0 => (([0,1,2]:List ℕ).map fun i => p[i]! * (s.idxOf i : ℤ)).sum
  | n+1 => (([0,1,2]:List ℕ).map fun i => p[i]! * work p (i::s.erase i) n).sum
private def regimes : List (List ℤ) := [[2,4,3],[7,1,1],[2,1,6]]
private def weights : List ℤ := [6,13,1]
private def total (s : List ℕ) (n : ℕ) : ℤ :=
  (([0,1,2]:List ℕ).map fun j => weights[j]! * work regimes[j]! s n).sum
-- The cost difference between the lists starting `i+1, i` and `i, i+1`.
private def gap (i n : ℕ) : ℤ := let j := (i+1)%3; let k := (i+2)%3
  total [j,i,k] n - total [i,j,k] n
-- $20\cdot 9^{n+1}\,E_i(n)$ for the theorem's witness.
private def scaledE (i n : ℕ) : ℤ := let j := (i+1)%3; let k := (i+2)%3
  (([0,1,2]:List ℕ).map fun t =>
    weights[t]! * ((regimes[t]!)[i]! - (regimes[t]!)[j]!) * (regimes[t]!)[k]! ^ n).sum

-- At depths 2, 3 and 4 the move-to-front cost difference equals $E_i(n)$ exactly.
example : ([2,3,4]:List ℕ).all (fun n => ([0,1,2]:List ℕ).all fun i => gap i n == scaledE i n) :=
  by decide
