/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.OffsetOwnerRebate
import Mathlib.Tactic

open MathlibExt.GameTheory.OffsetOwnerRebate

example : ¬stable 4 (5 / 4) 1 0 := by intro h; have q := h.2.2 1 (by decide); norm_num at q
