/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.BlockingPairDistance
import Mathlib.Tactic

open MathlibExt.GameTheory.BlockingPairDistance

example : ((max 0 ((3 : ℝ) + 1)) ^ 2 + (max 0 ((-2 : ℝ) + 1)) ^ 2) / 2 = 8 := by norm_num
example : Stable (fun i j : Bool => if i=j then 2 else 0) (fun _ _ => 0) := by
  intro i j _ h; exact lt_irrefl _ h.2
