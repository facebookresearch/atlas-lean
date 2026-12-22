/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.WholeCentPairClub
import Mathlib.Tactic

open MathlibExt.GameTheory.WholeCentPairClub

example : saving (fun _ : ℕ => 1) {3, 4}=1 := by decide
