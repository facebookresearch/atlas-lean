/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LagStreakFirstReversal
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Partition lengths at the two physical lags and count all valid
-- alternating assignments to each chain, including its starting bit.
-- Cross multiply the different string lengths using four tickets per
-- bit (one ticket for true, three for false).
example :
    let chain := fun (j : ℕ) => ∑ b : Fin 2,∏ i∈range (j+1),if (b.val+i)%2=0 then 3 else (1:ℕ)
    let hits := fun (d n : ℕ) => ∏ r∈range d,chain (((List.range n).filter fun i => i%d=r).length)
    let a := fun n => hits 2 n*4; let b := hits 3
    a 2=b 2 ∧ a 3>b 3 ∧ a 5=b 5 ∧ a 6<b 6 := by decide
