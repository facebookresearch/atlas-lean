/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ConsentSaleFinance
import Mathlib.Tactic

open MathlibExt.GameTheory.ConsentSaleFinance

example : bill (fun _ : Unit => 1) (fun _ => 3) 2 = 3 := by norm_num [bill]
