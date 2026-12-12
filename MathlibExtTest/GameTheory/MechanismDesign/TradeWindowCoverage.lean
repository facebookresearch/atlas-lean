/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TradeWindowCoverage
import Mathlib.Tactic

open MathlibExt.GameTheory.TradeWindowCoverage

example : coverage (m := 2) (k := 2) (fun _ j => if j.val=1 then 1 / 2 else 0) 1 2 = 1 / 2 := by
  norm_num [coverage, Fin.sum_univ_two]
