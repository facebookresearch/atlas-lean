/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PriorityTrancheLoss
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorityTrancheLoss

example : price 2 (fun _ => 1) (fun i => if i=0 then 3 else 1) (fun _ => 2) (fun _ => 1) = 4 := by
  norm_num [price, Finset.sum_range_succ]
