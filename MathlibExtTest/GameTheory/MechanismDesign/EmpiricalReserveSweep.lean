/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EmpiricalReserveSweep
import Mathlib.Tactic

open MathlibExt.GameTheory.EmpiricalReserveSweep

example : revenue (fun _ : Unit => 1) (fun _ => 8) (fun _ => 2) 6-
    revenue (fun _ : Unit => 1) (fun _ => 8) (fun _ => 2) 4 = 2 := by norm_num [revenue]
