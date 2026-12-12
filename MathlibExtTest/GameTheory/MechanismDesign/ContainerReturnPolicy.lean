/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ContainerReturnPolicy
import Mathlib.Tactic

open MathlibExt.GameTheory.ContainerReturnPolicy

example : Supports (fun _ : Unit => 3) (fun _ => 1) (fun _ : Unit => 3) (fun _ => 4) 0 1 2 := by
  norm_num [Supports]
