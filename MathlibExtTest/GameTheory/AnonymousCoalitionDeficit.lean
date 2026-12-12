/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AnonymousCoalitionDeficit
import Mathlib.Tactic

open MathlibExt.GameTheory.AnonymousCoalitionDeficit

example : ¬ Feasible 3 (fun k => ((k / 2 : ℕ) : ℝ)) 0 := by
  intro h; have := (odd_miners 1).2 h; norm_num at this
example : Feasible 1 (fun k => ((k / 2 : ℕ) : ℝ)) 0 := by simpa using (odd_miners 0).1
