/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.LotteryFamilyClone
import Mathlib.Tactic

open MathlibExt.GameTheory.LotteryFamilyClone

example : chances (fun _ : Unit => 1) (fun _ => 2) (fun _ => 1) 0 2 = (1 / 2, 1 / 4) := by
  norm_num [chances]
