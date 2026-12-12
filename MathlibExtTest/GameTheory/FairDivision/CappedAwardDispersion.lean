/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.CappedAwardDispersion
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.CappedAwardDispersion

-- Claims two and ten at level four give (2,4), whose squared cost 20 beats (1,5)'s 26.
example : (1 : ℝ) ^ 2 + 5 ^ 2 - ((min 2 4) ^ 2 + (min 10 4) ^ 2)=6 := by norm_num
