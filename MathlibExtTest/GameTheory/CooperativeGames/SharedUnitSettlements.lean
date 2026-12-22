/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.SharedUnitSettlements
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedUnitSettlements

example : product 2 1 4 1=product 2 1 4 2 := by decide
