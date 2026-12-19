/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CashFundedProjectLadder
import Mathlib.Tactic

open MathlibExt.GameTheory.CashFundedProjectLadder

example : profit (fun _ => 5) (fun _ => 4) 2 3 0 = 0 := by norm_num [profit]
