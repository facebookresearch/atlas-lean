/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RandomPriorityClaimMerger
import Mathlib.Tactic

open MathlibExt.GameTheory.RandomPriorityClaimMerger

example : outsider 4 3 2=2 := by norm_num [outsider]
