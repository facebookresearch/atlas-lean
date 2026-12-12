/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PassiveRebatePrice
import Mathlib.Tactic

open MathlibExt.GameTheory.PassiveRebatePrice

example : net 3 0 4 1 1=net 3 0 4 1 0 := by norm_num [net]
