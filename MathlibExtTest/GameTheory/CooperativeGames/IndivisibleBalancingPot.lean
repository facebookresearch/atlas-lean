/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.IndivisibleBalancingPot
import Mathlib.Tactic

open MathlibExt.GameTheory.IndivisibleBalancingPot

example : gainsProduct (fun _ : Unit => 5) 2 ∅ 2 = 10 := by norm_num [gainsProduct]
