/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FranchiseFeeCeiling
import Mathlib.Tactic

open MathlibExt.GameTheory.FranchiseFeeCeiling

example : Accepts (1 / 4) (1 / 2) (1 / 4) := by norm_num [Accepts]
