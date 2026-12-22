/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MeteredChannelLevel
import Mathlib.Tactic

open MathlibExt.GameTheory.MeteredChannelLevel

example : utility (1 / 4) (3 / 4) (1 / 2) < utility (1 / 4) (3 / 4) 0 := by norm_num [utility]
