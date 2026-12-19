/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MarketSharingTopups
import Mathlib.Tactic

open MathlibExt.GameTheory.MarketSharingTopups

example : ¬Stable (fun i : Bool => if i then 1 else 0) (fun i => if i then 2 else 3) := by
  intro h; have z := h true false (by decide); norm_num at z
