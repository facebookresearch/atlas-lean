/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.SharedCouponColdPairs
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedCouponColdPairs

example : ¬cold (fun _ => True) 1 1 := by
  intro h; rw [cold] at h; exact h.1 ⟨rfl, by decide, trivial⟩
