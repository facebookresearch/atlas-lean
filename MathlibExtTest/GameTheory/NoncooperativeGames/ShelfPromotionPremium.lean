/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ShelfPromotionPremium
import Mathlib.Tactic

open MathlibExt.GameTheory.ShelfPromotionPremium

example : share (fun _ : Fin 2 => 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2)=1 / 2 := by
  norm_num [share, Fin.sum_univ_two]
