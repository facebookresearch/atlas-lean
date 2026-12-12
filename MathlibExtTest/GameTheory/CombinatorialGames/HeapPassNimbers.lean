/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.HeapPassNimbers
import Mathlib.Tactic

open MathlibExt.GameTheory.HeapPassNimbers

example : Move 2 4 1 4 ∧ ¬Move 2 0 1 0 := by simp [Move]
