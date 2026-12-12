/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DisagreementCells
import Mathlib.Tactic

open MathlibExt.GameTheory.DisagreementCells

-- The offer (2,4) beats (4,1) at first disagreement zero but loses at disagreement two.
example : let x := fun b : Bool => if b then (2 : ℝ) else 4
    let y := fun b : Bool => if b then (4 : ℝ) else 1
    Wins x y 0 0 true ∧ Wins x y 2 0 false := by
  intro x y; constructor <;> intro j <;> cases j <;> norm_num [x, y]
