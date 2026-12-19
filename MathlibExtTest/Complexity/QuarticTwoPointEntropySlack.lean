/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuarticTwoPointEntropySlack
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open StatMech.Probability

-- The quartic lower bound at `b = 1`.
example : (1 : ℝ) ^ 4 / 4 ≤ 1 ^ 2 - tpl_ent (1 / 2) ((1 + 1) ^ 2) ((1 - 1) ^ 2) / 2 :=
  (quartic_two_point_entropy_slack 1 (by norm_num)).1

-- A strict gap at `b = 1` and at `b = -1`.
example : tpl_ent (1 / 2) ((1 + 1) ^ 2) ((1 - 1) ^ 2) / 2 < (1 : ℝ) ^ 2 := by
  have h := (quartic_two_point_entropy_slack (1 : ℝ) (by norm_num)).1
  linarith

example : tpl_ent (1 / 2) ((1 + -1) ^ 2) ((1 - -1) ^ 2) / 2 < (-1 : ℝ) ^ 2 := by
  have h := (quartic_two_point_entropy_slack (-1 : ℝ) (by norm_num)).1
  linarith

-- Equality at `b = 0`.
example : (0 : ℝ) ^ 2 = tpl_ent (1 / 2) ((1 + 0) ^ 2) ((1 - 0) ^ 2) / 2 :=
  (quartic_two_point_entropy_slack 0 (by norm_num)).2.mpr rfl
