/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CyclePayoffDrift
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclePayoffDrift

example : receipt 2 (fun _ => 3) (fun k => if k=0 then 1 / 2 else 1 / 4) 2=3 / 4 := by
  norm_num [receipt]
