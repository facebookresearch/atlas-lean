/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PriceProtectionRebates
import Mathlib.Tactic

open MathlibExt.GameTheory.PriceProtectionRebates

example : net 8 1 0 6 2 5 = 13 := by norm_num [net]
