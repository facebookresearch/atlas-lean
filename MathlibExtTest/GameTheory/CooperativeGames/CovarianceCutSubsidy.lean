/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CovarianceCutSubsidy
import Mathlib.Tactic

open MathlibExt.GameTheory.CovarianceCutSubsidy

example : charge (fun _ _ : Fin 3 => (2 : ℝ)) Finset.univ=18 := by norm_num [charge]
