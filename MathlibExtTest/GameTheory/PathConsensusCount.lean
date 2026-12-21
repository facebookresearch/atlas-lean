/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PathConsensusCount
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.PathConsensusCount

example : (words 3).card=5 := by decide

-- On three vertices, a single disagreement lets its end vertex gain by switching.
example : ¬ IsPureNash (![false, false, true] : Fin 3 → Bool) := by decide

-- On four vertices, `0, 0, 1, 1` is an equilibrium: both middle vertices are tied.
example : IsPureNash (![false, false, true, true] : Fin 4 → Bool) := by decide

-- The two consensus profiles and the two split profiles are the equilibria on four vertices.
example : #{b : Fin 4 → Bool | IsPureNash b} = 4 := by
  rw [card_isPureNash 1]; decide
