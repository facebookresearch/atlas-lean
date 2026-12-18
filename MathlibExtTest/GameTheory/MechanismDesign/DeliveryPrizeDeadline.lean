/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DeliveryPrizeDeadline
import Mathlib.Tactic

open MathlibExt.GameTheory.DeliveryPrizeDeadline

example : net 1 2 (1 / 2)=11 / 8 := by norm_num [net]
