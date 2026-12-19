/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EffortPaymentCap
import Mathlib.Tactic

open MathlibExt.GameTheory.EffortPaymentCap

example : Fits (1 / 2) (fun _ : Unit => 0) (fun _ => 1) 1 2 0 2 := by norm_num [Fits]
