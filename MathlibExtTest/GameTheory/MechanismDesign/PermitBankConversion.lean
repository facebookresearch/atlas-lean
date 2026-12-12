/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PermitBankConversion
import Mathlib.Tactic

open MathlibExt.GameTheory.PermitBankConversion

example : bill 1 2 (1 / 2) 0 1 2 2 = 11 / 2 := by norm_num [bill]
