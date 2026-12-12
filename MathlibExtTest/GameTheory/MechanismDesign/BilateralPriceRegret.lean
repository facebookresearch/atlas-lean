/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BilateralPriceRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.BilateralPriceRegret

example : lost 2 5 5 = 0 ∧ lost 2 5 6 = 3 := by norm_num [lost]
