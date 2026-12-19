/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ProtectedDraftRights
import Mathlib.Tactic

open MathlibExt.GameTheory.ProtectedDraftRights

example : quote (fun _ => 1 / 2) (fun _ => 4) (fun _ => 6) 2 1 (1 / 2)=7 / 2 := by
  norm_num [quote, Finset.sum_range_succ]
