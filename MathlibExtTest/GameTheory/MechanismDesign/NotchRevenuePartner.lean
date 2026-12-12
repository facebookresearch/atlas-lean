/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NotchRevenuePartner
import Mathlib.Tactic

open MathlibExt.GameTheory.NotchRevenuePartner

example : (accounts 3 (2 / 3)).1 = 2 / 3 := (partners 3 (by norm_num)).1.trans (by norm_num)
