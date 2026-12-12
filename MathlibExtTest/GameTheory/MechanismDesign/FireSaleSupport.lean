/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FireSaleSupport
import Mathlib.Tactic

open MathlibExt.GameTheory.FireSaleSupport

example : pressure (fun _ : Unit => 1) (fun _ => 4) (fun _ => 2) 0 3 = 4 := by norm_num [pressure]
