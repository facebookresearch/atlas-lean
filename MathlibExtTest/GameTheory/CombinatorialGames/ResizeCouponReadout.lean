/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.ResizeCouponReadout
import Mathlib.Tactic

open MathlibExt.GameTheory.ResizeCouponReadout

example : ¬noReply 5 {2, 3} (fun _ _ => False) 2 0 := by
  rintro ⟨_, _, e|h⟩; · omega
  exact h 2 (by decide) (by decide)
