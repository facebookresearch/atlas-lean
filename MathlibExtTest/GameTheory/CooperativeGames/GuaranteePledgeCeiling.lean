/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.GuaranteePledgeCeiling
import Mathlib.Tactic

open MathlibExt.GameTheory.GuaranteePledgeCeiling

example : cover (fun _ : Fin 2 => (4 : ℝ)) 0=4 := by norm_num [cover, Fin.sum_univ_two]
