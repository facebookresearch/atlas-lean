/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CircularPatronageReserve
import Mathlib.Tactic

open MathlibExt.GameTheory.CircularPatronageReserve

example : sites 2 Nat.cast (fun i => (i : ℝ) + 1) 2=(5, 3) := by norm_num [sites]
