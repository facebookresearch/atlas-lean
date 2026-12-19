/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PairWorkshopReplication
import Mathlib.Tactic

open MathlibExt.GameTheory.PairWorkshopReplication

example : output 3 (fun _ => 3) (fun _ => 1) (fun i => if i=1 then 1 else 0)
    (fun i => if i=2 then 1 else 0)=8 := by norm_num [output, Finset.sum_range_succ]
