/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RandomizedCommonProxy
import Mathlib.Tactic

open MathlibExt.GameTheory.RandomizedCommonProxy

example : loss 0=(0, 1 / 4) ∧ loss 1=(1 / 4, 0) := by norm_num [loss]
