/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.BlocIndexConflict
import Mathlib.Tactic

open MathlibExt.GameTheory.BlocIndexConflict

example : power [2, 1, 1, 1, 1] 5 0=(5 / 17, 2 / 5) := by decide +kernel
