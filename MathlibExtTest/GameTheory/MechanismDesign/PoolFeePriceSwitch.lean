/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PoolFeePriceSwitch
import Mathlib.Tactic

open MathlibExt.GameTheory.PoolFeePriceSwitch

example : gain 1 1 2 (1 / 4) (1 / 2)=3 / 4 := by norm_num [gain]
