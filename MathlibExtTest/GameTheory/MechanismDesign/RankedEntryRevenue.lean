/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RankedEntryRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.RankedEntryRevenue

example : revenue 2 (fun _ => 1) (fun j => if j<2 then 5 else 2) = 9 := by
  norm_num [revenue, Finset.sum_range_succ]

-- Inserting 8 at the top makes it the first bid and shifts the old top bid to rank one.
example : insertBid (fun j => if j<2 then 5 else 2) 0 8 0 = 8 ∧
    insertBid (fun j => if j<2 then 5 else 2) 0 8 1 = 5 ∧
    revenue 2 (fun _ => 1) (insertBid (fun j => if j<2 then 5 else 2) 0 8) = 15 := by
  norm_num [insertBid, revenue, Finset.sum_range_succ]

-- Inserting 4 at the first losing rank raises the receipts from 9 to 13.
example : revenue 2 (fun _ => 1) (insertBid (fun j => if j<2 then 5 else 2) 2 4) = 13 := by
  norm_num [insertBid, revenue, Finset.sum_range_succ]
