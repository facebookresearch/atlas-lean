/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DurableGoodWaiting
import Mathlib.Tactic

open MathlibExt.GameTheory.DurableGoodWaiting

example : early (1 / 2) (3 / 8) (1 / 4) (1 / 2)=0 := by norm_num [early]

example {k : ℝ} (hk : k ∈ Set.Icc 0 1) : early (1 / 2) (3 * k / 4) (k / 2) k=0 := by
  apply ((prices (1 / 2) (1 / 2) (by norm_num) (by norm_num)).1 k hk _).2
  ring
