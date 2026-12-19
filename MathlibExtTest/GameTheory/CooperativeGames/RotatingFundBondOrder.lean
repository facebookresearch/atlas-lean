/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RotatingFundBondOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.RotatingFundBondOrder

example : due 2 3 4=80 := by norm_num [due]
