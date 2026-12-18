/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PooledMeterThreshold
import Mathlib.Tactic

open MathlibExt.GameTheory.PooledMeterThreshold

example : bill (4 / 3) 4 5 < bill (4 / 3) 4 4 := by norm_num [bill]
