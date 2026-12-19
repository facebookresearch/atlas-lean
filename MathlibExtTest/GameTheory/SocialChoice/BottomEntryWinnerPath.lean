/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BottomEntryWinnerPath
import Mathlib.Tactic

open MathlibExt.GameTheory.BottomEntryWinnerPath

example : tally (fun j => (j : ℝ)) 0 0=3 := by norm_num [tally]
