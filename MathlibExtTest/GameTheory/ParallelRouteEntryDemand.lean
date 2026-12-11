/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParallelRouteEntryDemand
import Mathlib.Tactic

open MathlibExt.GameTheory.ParallelRouteEntryDemand

example : demand (fun _ : Bool => 1) (fun i => if i then 3 else 1) 3 = 2 := by norm_num [demand]
