/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.OppositeParityPrizeSweep
import Mathlib.Tactic

open MathlibExt.GameTheory.OppositeParityPrizeSweep

example : sweep (some 2) 0 2 true=true := (ends 0 2 2 (by decide) (by decide)).2 (by decide)
