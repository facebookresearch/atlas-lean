/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReplicatedPeakCore
import Mathlib.Tactic

open MathlibExt.GameTheory.ReplicatedPeakCore

example : peak (3 / 4) 2 3=9 / 4 := by norm_num [peak]
