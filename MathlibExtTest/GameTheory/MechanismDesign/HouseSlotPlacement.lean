/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HouseSlotPlacement
import Mathlib.Tactic

open MathlibExt.GameTheory.HouseSlotPlacement

example : total 2 (fun j => (4 : ℝ) - j) (fun _ => 1) 3 1=15 := by
  norm_num [total, Finset.sum_range_succ]
