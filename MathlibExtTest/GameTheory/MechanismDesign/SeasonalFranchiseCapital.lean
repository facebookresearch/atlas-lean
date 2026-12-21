/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SeasonalFranchiseCapital
import Mathlib.Tactic

open MathlibExt.GameTheory.SeasonalFranchiseCapital

example : cash (fun _ => 2) (fun _ => 3) 4 2=7 := by norm_num [cash]
