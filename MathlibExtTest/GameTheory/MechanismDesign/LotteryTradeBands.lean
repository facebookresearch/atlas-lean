/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LotteryTradeBands
import Mathlib.Tactic

open MathlibExt.GameTheory.LotteryTradeBands

example : protects 1 (fun _ _ => 2) (fun _ => 1) 2 := by
  refine ⟨by norm_num, by simp, ?_⟩; intro i j a b
  have x : i=0 := by omega
  have y : j=1 := by omega
  subst i; subst j; norm_num
