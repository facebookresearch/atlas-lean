/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.BlockingCountMoments
import Mathlib.Tactic

open MathlibExt.GameTheory.BlockingCountMoments

example : count (fun _ : Bool => 1) (fun b => if b then 1 else 0)=1 := by norm_num [count]
