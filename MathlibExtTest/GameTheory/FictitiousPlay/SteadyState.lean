/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.SteadyState
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.FictitiousPlay

-- Coordination at (false,false) is strict, even though neither action is strictly dominant.
private def coord (i j : Bool) : ℝ := if i = j then 1 else 0

example : Absorbing coord coord false false := by
  apply absorbing_of_strictNash <;> intro k hk <;> cases k <;> norm_num [coord] at *
