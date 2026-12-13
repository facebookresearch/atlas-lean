/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CommitmentOrderSurplus
import Mathlib.Tactic

open MathlibExt.GameTheory.CommitmentOrderSurplus

example : pay (1 / 2) 0 0=(0, 0) := by norm_num [pay]
