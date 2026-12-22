/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.OverhangSeatTies
import Mathlib.Tactic

open MathlibExt.GameTheory.OverhangSeatTies

example : curve (fun k => if k=0 then 2 else 1) 3=9 := by norm_num [curve, Finset.sum_range_succ]
