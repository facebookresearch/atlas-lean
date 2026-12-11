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
