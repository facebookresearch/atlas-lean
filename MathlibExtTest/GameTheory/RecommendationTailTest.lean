/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RecommendationTailTest
import Mathlib.Tactic

open MathlibExt.GameTheory.RecommendationTailTest

example : Allowed (fun _ : Bool => (1 : ℝ)) (3 / 2) (fun i => if i then 1 else 1 / 2) := by
  refine ⟨fun i => ?_, ?_⟩; · cases i <;> norm_num [Set.mem_Icc]
  norm_num
