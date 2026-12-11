/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.RatioCutWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.RatioCutWelfare

example : (3 + 2 - 4 : ℝ) / (5 + 2)=1 / 7 ∧ 4 + 5 * (1 / 7 : ℝ) = 3 + 2 * (1 - 1 / 7) := by norm_num
