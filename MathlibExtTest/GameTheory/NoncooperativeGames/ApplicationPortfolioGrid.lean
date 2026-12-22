/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ApplicationPortfolioGrid
import Mathlib.Tactic

open MathlibExt.GameTheory.ApplicationPortfolioGrid

example : pay 1 (fun _ => 1) 1=0 := by norm_num [pay, Fin.sum_univ_one]
