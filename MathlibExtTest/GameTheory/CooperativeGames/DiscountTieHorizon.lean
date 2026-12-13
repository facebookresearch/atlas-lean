/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.DiscountTieHorizon
import Mathlib.Tactic

open MathlibExt.GameTheory.DiscountTieHorizon

example : value 2 (fun i => (i : ℝ)) (1 / 2)=1 := by norm_num [value, Finset.sum_range_succ]
