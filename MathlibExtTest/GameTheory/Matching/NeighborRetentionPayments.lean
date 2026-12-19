/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.NeighborRetentionPayments
import Mathlib.Tactic

open MathlibExt.GameTheory.NeighborRetentionPayments

example : Protects 1 (fun _ => 5) (fun _ => 3) (fun i => if i=0 then 2 else 3) := by
  constructor
  · intro i hi; interval_cases i <;> norm_num
  · intro i hi; interval_cases i; norm_num
