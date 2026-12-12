/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PathDividendCore
import Mathlib.Tactic

open MathlibExt.GameTheory.PathDividendCore

example : paid 2 (fun _ => 3) (fun i => if i=0 then 1 else 2) (fun i => decide (i=1)) = 4 := by
  norm_num [paid, Finset.sum_range_succ]
