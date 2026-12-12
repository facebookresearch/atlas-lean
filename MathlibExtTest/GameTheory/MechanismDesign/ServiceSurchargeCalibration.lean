/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ServiceSurchargeCalibration
import Mathlib.Tactic

open MathlibExt.GameTheory.ServiceSurchargeCalibration

example : bill (1 / 2) (fun _ => 1) 0 0 = 2 := by norm_num [bill]
