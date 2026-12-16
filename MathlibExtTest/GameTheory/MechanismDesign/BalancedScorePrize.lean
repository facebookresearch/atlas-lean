/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BalancedScorePrize
import Mathlib.Tactic

open MathlibExt.GameTheory.BalancedScorePrize

example : share (fun _ : Bool => 1 / 2) (fun _ => 1 / 2) (fun j => if j then 1 else 0) true=1 := by
  norm_num [share, Finset.sum_erase_eq_sub]
