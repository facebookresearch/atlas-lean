/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.DropoutProofSeed
import Mathlib.Tactic

open MathlibExt.GameTheory.DropoutProofSeed

example : runs (fun i => (i : ℝ) + 1) (fun _ => 1) [0, 1, 2] 1 := by norm_num [runs]
