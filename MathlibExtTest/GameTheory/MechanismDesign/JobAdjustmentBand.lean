/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JobAdjustmentBand
import Mathlib.Tactic

open MathlibExt.GameTheory.JobAdjustmentBand

example : consistent (fun _ : Unit => 1) (fun _ => 1) (1 / 2) 0 0 2 2 := by norm_num [consistent]
