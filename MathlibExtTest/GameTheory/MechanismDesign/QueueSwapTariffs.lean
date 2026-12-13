/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QueueSwapTariffs
import Mathlib.Tactic

open MathlibExt.GameTheory.QueueSwapTariffs

example : clears (1 / 3) 0 2 (2 / 3) := by norm_num [clears]
