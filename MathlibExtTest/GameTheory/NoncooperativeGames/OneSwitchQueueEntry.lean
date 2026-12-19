/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.OneSwitchQueueEntry
import Mathlib.Tactic

open MathlibExt.GameTheory.OneSwitchQueueEntry

example : bill (2 / 3) 1 (1 / 4) (10 / 3) 3 true < bill (2 / 3) 1 (1 / 4) (10 / 3) 3 false := by
  norm_num [bill]
