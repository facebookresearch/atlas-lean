/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PackageEntryRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.PackageEntryRevenue

example : revenue 1 1 0 = 1 ∧ revenue 1 1 1 = 0 := by norm_num [revenue]
example : revenue 8 3 0 = 3 ∧ revenue 8 3 5 = 8 ∧ revenue 8 3 9 = 5 := by norm_num [revenue]
example : revenue 8 4 0 = revenue 8 4 9 := by norm_num [revenue]
