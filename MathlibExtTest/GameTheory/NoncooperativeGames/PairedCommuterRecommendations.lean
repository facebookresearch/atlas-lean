/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PairedCommuterRecommendations
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedCommuterRecommendations

example : gain 5 3=6 ∧ gain 5 2= -2 := by norm_num [gain]
