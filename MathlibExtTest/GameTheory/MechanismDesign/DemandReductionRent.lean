/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DemandReductionRent
import Mathlib.Tactic

open MathlibExt.GameTheory.DemandReductionRent

example : utility (fun _ => 5) (fun k => (k : ℝ)) 3=6 := by
  norm_num [utility, Finset.sum_range_succ]
