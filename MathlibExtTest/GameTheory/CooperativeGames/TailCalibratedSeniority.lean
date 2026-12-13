/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.TailCalibratedSeniority
import Mathlib.Tactic

open MathlibExt.GameTheory.TailCalibratedSeniority

example : paid (1 / 4) (1 / 3) (5 / 12) (1 / 2) (1 / 12) (1 / 4) (1 / 6) (1 / 12) (1 / 4) (1 / 6)=
    (1 / 8, 1 / 6, 5 / 24) := by norm_num [paid]
