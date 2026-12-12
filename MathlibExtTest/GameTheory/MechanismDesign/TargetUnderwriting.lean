/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TargetUnderwriting
import Mathlib.Tactic

open MathlibExt.GameTheory.TargetUnderwriting

example : bill (fun _ : Unit => 1) (fun _ => 5) 6 1=2 := by norm_num [bill]
