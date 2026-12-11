/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TickExposureRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.TickExposureRegret Finset

example : utility (fun S : Finset Bool => if S=univ then 5 else 0) (fun _ => 1) univ = 3 := by
  norm_num [utility]
