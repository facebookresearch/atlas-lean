/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.CooldownSubtraction
import Mathlib.Tactic

open MathlibExt.GameTheory.CooldownSubtraction

example : frame 7 0 0=3 ∧ frame 7 0 1=0 ∧ frame 7 0 2=2 := by decide +kernel
