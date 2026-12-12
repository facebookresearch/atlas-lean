/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ContractBondCostLaw
import Mathlib.Tactic

open MathlibExt.GameTheory.ContractBondCostLaw

example : optionMargin (fun _ => 1 / 3) 3 = 2 := by norm_num [optionMargin, Finset.sum_range_succ]
