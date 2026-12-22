/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.OutputRatchetJump
import Mathlib.Tactic

open MathlibExt.GameTheory.OutputRatchetJump

example : net 3 4 (1 / 2) 1 4=net 3 4 (1 / 2) 3 0 := by norm_num [net]
