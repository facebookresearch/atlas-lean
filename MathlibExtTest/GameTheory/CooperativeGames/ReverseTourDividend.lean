/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReverseTourDividend
import Mathlib.Tactic

open MathlibExt.GameTheory.ReverseTourDividend

example : tickets (fun i => if i % 2=0 then 2 else 5) 4=7 := by decide
