/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InterlineClearingIncidence
import Mathlib.Tactic

open MathlibExt.GameTheory.InterlineClearingIncidence

example : cash 10 1 20 1 2 3 4=14 := by norm_num [cash]
