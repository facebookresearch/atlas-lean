/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.FiniteJumpObservables
import Mathlib.Tactic.NormNum

/-! # Tests for single-site increments and product defects -/

@[expose] public section

example : FiniteJump.generator (fun (_ : ℝ) (_ : Unit) => 2) (fun x _ => x + 3)
    (fun x => x ^ 2) 1 = 30 := by norm_num [FiniteJump.generator]

example (p q : ℝ) :
    (∑ i : Bool, (if i then p else q) * (if Function.update id true false i then 1 else 0 : ℝ)) -
      (∑ i : Bool, (if i then p else q) * (if i then 1 else 0 : ℝ)) = -p := by
  simp

example : (2 : ℝ) * (1 - (1 / 4) * 3) / (1 - (1 / 4) * 2) = 1 := by norm_num
