/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TwoPartUsageCliff
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoPartUsageCliff

example : 16 * (cash 1 (1 / 4) (9 / 32) + cash (3 / 2) (1 / 4) (9 / 32))=17 := by norm_num [cash]
