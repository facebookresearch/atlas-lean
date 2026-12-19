/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RescueSplitDefaultCliff
import Mathlib.Tactic

open MathlibExt.GameTheory.RescueSplitDefaultCliff

example : receipts 10 2 4 (1 / 2) 3=9 ∧ receipts 10 2 4 (1 / 2) 2=14 := by norm_num [receipts]
