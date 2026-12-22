/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.TerminalDominoCensus
import Mathlib.Tactic

open MathlibExt.GameTheory.TerminalDominoCensus

example : ¬ ∃ g, Terminal 12 3 g := by rw [census]; decide
