/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoreTransferCuts
import Mathlib.Tactic

open MathlibExt.GameTheory.CoreTransferCuts

example : changed (fun _ : Bool => 3) (fun i j => if i && !j then 2 else 0) true = 1 := by
  norm_num [changed]
