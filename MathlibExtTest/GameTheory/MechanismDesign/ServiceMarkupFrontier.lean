/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ServiceMarkupFrontier
import Mathlib.Tactic

open MathlibExt.GameTheory.ServiceMarkupFrontier

example : accounts (fun _ : Unit => 4) (fun _ => 1) (fun _ => 1) = (3, 1 / 2) := by
  norm_num [accounts]
