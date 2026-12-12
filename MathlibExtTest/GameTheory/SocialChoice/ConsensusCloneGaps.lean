/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ConsensusCloneGaps
import Mathlib.Tactic

open MathlibExt.GameTheory.ConsensusCloneGaps

example : gap (n := 1) (fun _ => 3) (fun _ => 2) 0 = 2 := by norm_num [gap, Fin.sum_univ_one]
