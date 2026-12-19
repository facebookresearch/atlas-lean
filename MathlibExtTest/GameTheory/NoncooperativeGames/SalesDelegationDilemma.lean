/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.SalesDelegationDilemma
import Mathlib.Tactic

open MathlibExt.GameTheory.SalesDelegationDilemma

example : profit 5 1 1=2 ∧ profit 5 0 0=25 / 9 := by norm_num [profit]
